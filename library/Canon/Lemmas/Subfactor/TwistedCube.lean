import Canon.Lemmas.Subfactor.BimoduleTwist
import Canon.Lemmas.Subfactor.BimoduleInvertible
import Canon.Subfactor.BimodCat

/-!
# The twisted bimodule of an endomorphism of order three

For an endomorphism `θ` of an algebra `A` with `θ ∘ θ ∘ θ = id`, the regular bimodule `A_θ` of
`A` with the right action twisted by `θ` satisfies `A_θ ⊗_A (A_θ ⊗_A A_θ) ≅ A` in the category
of bimodules over `A` (`Subfactor.nonempty_twisted_cube_iso_unit`): twisted bimodules multiply
like the endomorphisms that twist them.
-/

open CategoryTheory MonoidalCategory

universe w u

namespace Subfactor

variable {k : Type w} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

/-- For an endomorphism `θ` of `A` with `θ (θ (θ a)) = a` for all `a`, the bimodule `S = A_θ`
(the regular bimodule with the right action twisted by `θ`) has `S ⊗ (S ⊗ S) ≅ A` as bimodules
over `A`. -/
theorem nonempty_twisted_cube_iso_unit (θ : A →ₐ[k] A) (hθ : ∀ a, θ (θ (θ a)) = a)
    (S : BimodCatB k A) (hS : S = algBimod (AlgHom.id k A) θ) :
    Nonempty (S ⊗ (S ⊗ S) ≅ 𝟙_ (BimodCatB k A)) := by
  subst hS
  have e₁ : bimodTensor (algBimod (AlgHom.id k A) θ)
      (bimodTensor (algBimod (AlgHom.id k A) θ) (algBimod (AlgHom.id k A) θ)) ≅
        bimodTensor (algBimod (AlgHom.id k A) θ) (algBimod (AlgHom.id k A) (θ.comp θ)) :=
    bimodTensor.mapIso (Iso.refl _) (algBimod.twistIso θ θ)
  have e₂ := algBimod.twistIso θ (θ.comp θ)
  have e₃ : algBimod (AlgHom.id k A) (θ.comp (θ.comp θ)) ≅ regularBimod k A :=
    algBimod.innerIso 1 _ fun a => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, hθ, Units.val_one, inv_one, Units.val_one,
        one_mul, mul_one]
  exact ⟨e₁ ≪≫ e₂ ≪≫ e₃⟩

end Subfactor
