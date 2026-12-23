/-
Change of group along a composite homomorphism.
-/
import Canon.Lemmas.TensorCat.VecG.Pushforward
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Change of group along a composite

* `TensorCat.VecG.pushforwardCompIso`: change of group along `φ`, then along `ψ`, is change of
  group along a homomorphism compatible with the cocycles whose underlying map is `ψ ∘ φ`;
* `TensorCat.VecG.isMonoidal_pushforwardCompIso`: the isomorphism is monoidal.
-/

open CategoryTheory MonoidalCategory

universe u v₁ v₂ v₃

namespace TensorCat

namespace VecG

variable {k : Type u} [CommRing k] {H : Type v₁} [Group H] {G : Type v₂} [Group G]
  {K : Type v₃} [Group K] {ωH : groupCohomology.mulCocycles₃ H kˣ}
  {ωG : groupCohomology.mulCocycles₃ G kˣ} {ωK : groupCohomology.mulCocycles₃ K kˣ}
  (φ : CocycleHom ωH ωG) (ψ : CocycleHom ωG ωK) (χ : CocycleHom ωH ωK)

/-- The basis vectors keep their degrees. -/
theorem degPreserving_pushComp (h : ∀ a, χ.toMonoidHom a = ψ.toMonoidHom (φ.toMonoidHom a))
    (X : VecG k ωH) :
    Obj.DegPreserving (pushObj ωK ψ.toMonoidHom (pushObj ωG φ.toMonoidHom X))
      (pushObj ωK χ.toMonoidHom X) (Equiv.refl X.ι) :=
  fun i => h (X.deg i)

/-- Change of group along two homomorphisms in turn is change of group along a homomorphism
with the composite underlying map. -/
def pushforwardCompIso (h : ∀ a, χ.toMonoidHom a = ψ.toMonoidHom (φ.toMonoidHom a)) :
    pushforward φ ⋙ pushforward ψ ≅ pushforward χ :=
  NatIso.ofComponents
    (fun X => monoIso (Equiv.refl X.ι) (degPreserving_pushComp φ ψ χ h X) fun _ => 1)
    fun {X Y} f => by
      apply hom_ext
      intro (i : X.ι) (j : Y.ι)
      change mat (pushMap ωK ψ.toMonoidHom (pushMap ωG φ.toMonoidHom f) ≫
          mono (X := pushObj ωK ψ.toMonoidHom (pushObj ωG φ.toMonoidHom Y))
            (Y := pushObj ωK χ.toMonoidHom Y) (Equiv.refl Y.ι) (degPreserving_pushComp φ ψ χ h Y)
                fun _ => ((1 : kˣ) : k)) i j =
        mat (mono (X := pushObj ωK ψ.toMonoidHom (pushObj ωG φ.toMonoidHom X))
            (Y := pushObj ωK χ.toMonoidHom X) (Equiv.refl X.ι) (degPreserving_pushComp φ ψ χ h X)
                (fun _ => ((1 : kˣ) : k)) ≫
          pushMap ωK χ.toMonoidHom f) i j
      erw [mat_comp_mono, mat_mono_comp, Units.val_one, mul_one, one_mul]
      rfl

theorem pushforwardCompIso_hom_app
    (h : ∀ a, χ.toMonoidHom a = ψ.toMonoidHom (φ.toMonoidHom a)) (X : VecG k ωH) :
    (pushforwardCompIso φ ψ χ h).hom.app X =
      mono (X := pushObj ωK ψ.toMonoidHom (pushObj ωG φ.toMonoidHom X))
        (Y := pushObj ωK χ.toMonoidHom X) (Equiv.refl X.ι) (degPreserving_pushComp φ ψ χ h X)
            fun _ => 1 :=
  mono_congr (he := degPreserving_pushComp φ ψ χ h X) (fun _ => rfl) (fun _ => Units.val_one)

/-- The isomorphism with the composite is monoidal. -/
theorem isMonoidal_pushforwardCompIso
    (h : ∀ a, χ.toMonoidHom a = ψ.toMonoidHom (φ.toMonoidHom a)) :
    NatTrans.IsMonoidal (pushforwardCompIso φ ψ χ h).hom where
  unit := by
    rw [Functor.LaxMonoidal.comp_ε, pushforwardCompIso_hom_app]
    change ((pushε ψ).hom ≫ pushMap ωK ψ.toMonoidHom (pushε φ).hom) ≫ _ = (pushε χ).hom
    rw [pushε_hom_eq, pushε_hom_eq, pushε_hom_eq, pushMap_mono, mono_comp_mono]
    erw [mono_comp_mono]
    refine mono_congr (fun _ => rfl) ?_
    intro
    simp
  tensor X Y := by
    rw [Functor.LaxMonoidal.comp_μ, MonoidalCategory.tensorHom_def,
      pushforwardCompIso_hom_app, pushforwardCompIso_hom_app, pushforwardCompIso_hom_app]
    change ((pushμ ψ _ _).hom ≫ pushMap ωK ψ.toMonoidHom (pushμ φ X Y).hom) ≫ _ =
      _ ≫ (pushμ χ X Y).hom
    rw [pushμ_hom_eq, pushμ_hom_eq, pushμ_hom_eq, pushMap_mono, mono_comp_mono]
    erw [mono_comp_mono, mono_whiskerRight, whiskerLeft_mono, mono_comp_mono, mono_comp_mono]
    refine mono_congr (fun _ => rfl) ?_
    intro
    simp

end VecG

end TensorCat
