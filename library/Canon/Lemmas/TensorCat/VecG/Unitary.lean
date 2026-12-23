/-
Graded vector spaces over the complex numbers in the matrix model: the unitary structure.
-/
import Canon.Lemmas.TensorCat.VecG.AdjointSqrt
import Canon.Lemmas.TensorCat.VecG.PushforwardBraided
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.TensorCat.Unitary

/-!
# `Vec_G^ω` over the complex numbers as a unitary fusion category

The conjugate transpose (`TensorCat.VecG.adjoint`) is a dagger on `TensorCat.VecG ℂ ω`. When
the cocycle takes values of absolute value one and `G` is finite, `Vec_G^ω` is a unitary
fusion category; with the braiding of an abelian 3-cocycle of absolute value one it is a
unitary braided fusion category, and a unitary modular category when the pairing
`c g h * c h g` is non-degenerate.

* instances `DaggerCategory (VecG ℂ ω)`, `IsUnitaryFusion (VecG ℂ ω)` and
  `IsUnitaryBraidedFusion (VecG ℂ (toCocycle ζ))`.
* `TensorCat.VecG.isUnitaryModular`: the unitary modular category of a non-degenerate
  abelian 3-cocycle.
* `TensorCat.VecG.pushforward_map_dagger`, `TensorCat.VecG.dagger_ε_pushforward`,
  `TensorCat.VecG.dagger_μ_pushforward`: the change of group functor is unitary;
  `TensorCat.VecG.pushforward_isEquivalence`: along a bijection it is an equivalence.
-/

universe v

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology

section Fusion

variable {G : Type v} [Group G] {ω : mulCocycles₃ G ℂˣ}

/-- The dagger of `Vec_G^ω` over the complex numbers: the conjugate transpose. -/
instance instDaggerCategory : DaggerCategory (VecG ℂ ω) where
  dagger :=
    { toFun := adjoint
      map_add' := adjoint_add
      map_smul' := adjoint_smul }
  dagger_comp := adjoint_comp
  dagger_dagger := adjoint_adjoint

/-- The dagger of `Vec_G^ω` is the conjugate transpose. -/
theorem dagger_eq_adjoint {X Y : VecG ℂ ω} (f : X ⟶ Y) :
    DaggerCategory.dagger f = adjoint f := rfl

/-- For a finite group `G` and a 3-cocycle with values of absolute value one, `Vec_G^ω` over
the complex numbers is a unitary fusion category. -/
instance isUnitaryFusion [Finite G] [IsUnitaryCocycle ω] : IsUnitaryFusion (VecG ℂ ω) where
  eq_zero_of_dagger_comp_self f h := eq_zero_of_adjoint_comp_self f h
  exists_comp_dagger_eq f := (exists_adjoint_eq_self_sqrt f).imp fun _ h => h.2
  dagger_tensorHom f g := adjoint_tensorHom f g
  dagger_associator X Y Z := adjoint_associator_hom X Y Z
  dagger_leftUnitor X := adjoint_leftUnitor_hom X
  dagger_rightUnitor X := adjoint_rightUnitor_hom X

end Fusion

section Braided

variable {G : Type v} [CommGroup G] [Finite G] {ζ : mulAbelianCocycles₃ G ℂˣ}
  [IsUnitaryAbelianCocycle ζ]

/-- For a finite abelian group `G` and an abelian 3-cocycle with values of absolute value
one, `Vec_G^(ω,c)` over the complex numbers is a unitary braided fusion category. -/
instance isUnitaryBraidedFusion :
    IsUnitaryBraidedFusion (VecG ℂ (mulAbelianCocycles₃.toCocycle ζ)) where
  dagger_braiding X Y := adjoint_braiding_hom X Y

/-- For a finite abelian group `G` and an abelian 3-cocycle with values of absolute value
one whose pairing `c g h * c h g` is non-degenerate, `Vec_G^(ω,c)` over the complex numbers
is a unitary modular category. -/
theorem isUnitaryModular (hζ : ∀ g : G, (∀ h : G, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1) :
    IsUnitaryModular (VecG ℂ (mulAbelianCocycles₃.toCocycle ζ)) where
  hasTrivialMugerCenter := hasTrivialMugerCenter hζ

end Braided

section Pushforward

variable {H : Type v} [Group H] {G : Type v} [Group G]
  {ωH : mulCocycles₃ H ℂˣ} {ωG : mulCocycles₃ G ℂˣ} (φ : CocycleHom ωH ωG)

/-- The change of group functor commutes with the daggers: it does not change matrices. -/
theorem pushforward_map_dagger {X Y : VecG ℂ ωH} (f : X ⟶ Y) :
    (pushforward φ).map (DaggerCategory.dagger f) =
      DaggerCategory.dagger ((pushforward φ).map f) := rfl

/-- The comparison `𝟙 ⟶ F 𝟙` of the change of group functor is unitary. -/
theorem dagger_ε_pushforward :
    DaggerCategory.dagger (Functor.LaxMonoidal.ε (pushforward φ)) =
      Functor.OplaxMonoidal.η (pushforward φ) := by
  change adjoint (pushε φ).hom = (pushε φ).inv
  rw [pushε, monoIso_hom, monoIso_inv, adjoint_mono]
  exact mono_congr (fun _ => rfl) (fun _ => by simp)

/-- The comparison `F X ⊗ F Y ⟶ F (X ⊗ Y)` of the change of group functor is unitary. -/
theorem dagger_μ_pushforward (X Y : VecG ℂ ωH) :
    DaggerCategory.dagger (Functor.LaxMonoidal.μ (pushforward φ) X Y) =
      Functor.OplaxMonoidal.δ (pushforward φ) X Y := by
  change adjoint (pushμ φ X Y).hom = (pushμ φ X Y).inv
  rw [pushμ, monoIso_hom, monoIso_inv, adjoint_mono]
  exact mono_congr (fun _ => rfl) (fun _ => by simp)

/-- The change of group functor along a bijective homomorphism is an equivalence. -/
theorem pushforward_isEquivalence (hφ : Function.Bijective φ.toMonoidHom) :
    (pushforward φ).IsEquivalence := by
  have := pushforward_full φ hφ.1
  have : (pushforward φ).EssSurj :=
    ⟨fun X => (essImage_pushforward_iff φ X).2 fun i => hφ.2 (X.deg i)⟩
  exact { }

end Pushforward

end VecG

end TensorCat
