import Canon.Lemmas.SSet.HomSpaceNerveCat
import Canon.Lemmas.SSet.UliftUniverse

/-!
# Mapping spaces in a larger universe

The mapping spaces of a lifted simplicial set are the lifts of its mapping spaces.

## Main results

* `SSet.Ulift.exists_homSpace_iso`: the isomorphism, with the cylinders it corresponds to.
* `SSet.Ulift.nonempty_homSpace_iso`: the isomorphism alone.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.Ulift

variable {X Z : SSet.{u}} (a b : X _⦋0⦌)

/-- The lift of a cylinder, out of the cylinder of the lift, with the interval first. -/
def intervalTensorIso (Z : SSet.{u}) :
    uliftFunctor.{v}.obj (Δ[1] ⊗ Z) ≅ Δ[1] ⊗ uliftFunctor.{v}.obj Z :=
  tensorIso Δ[1] Z ≪≫ whiskerRightIso (simplexIso ⦋1⦌) _

lemma lift_const_intervalTensorIso_inv (Z : SSet.{u}) (i : Fin 2) :
    lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ (intervalTensorIso.{v} Z).inv =
      uliftFunctor.{v}.map (lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Z)) :=
  rfl

/-- A mapping space of a lift is the lift of the mapping space, compatibly with the cylinders of
the maps into them. -/
theorem exists_homSpace_iso :
    ∃ Φ : uliftFunctor.{v}.obj (homSpace X a b) ≅
      homSpace (uliftFunctor.{v}.obj X) (ULift.up a) (ULift.up b),
      ∀ {T : SSet.{u}} (f : T ⟶ homSpace X a b),
        homSpaceCylinder (uliftFunctor.{v}.map f ≫ Φ.hom) =
          (intervalTensorIso.{v} T).inv ≫ uliftFunctor.{v}.map (homSpaceCylinder f) := by
  obtain ⟨Φ, hΦ⟩ := exists_homSpaceCylinder_eq
    ((intervalTensorIso.{v} (homSpace X a b)).inv ≫
      uliftFunctor.{v}.map (homSpaceCylinder (𝟙 (homSpace X a b))))
    (X := uliftFunctor.{v}.obj X) (x := ULift.up a) (y := ULift.up b)
    (by rw [← Category.assoc, lift_const_intervalTensorIso_inv, ← Functor.map_comp,
      lift_const_zero_homSpaceCylinder]; rfl)
    (by rw [← Category.assoc, lift_const_intervalTensorIso_inv, ← Functor.map_comp,
      lift_const_one_homSpaceCylinder]; rfl)
  have hc : ∀ {T : SSet.{u}} (f : T ⟶ homSpace X a b),
      homSpaceCylinder (uliftFunctor.{v}.map f ≫ Φ) =
        (intervalTensorIso.{v} T).inv ≫ uliftFunctor.{v}.map (homSpaceCylinder f) := fun f ↦ by
    refine ((homSpaceCylinder_comp _ Φ).trans (congrArg (_ ≫ ·) hΦ)).trans ?_
    conv_rhs => rw [← Category.comp_id f, homSpaceCylinder_comp, Functor.map_comp]
    rfl
  have bij : ∀ T : SSet.{u},
      Function.Bijective fun f : T ⟶ homSpace X a b ↦ uliftFunctor.{v}.map f ≫ Φ := by
    intro T
    refine ⟨fun f g h ↦ homSpaceCylinder_injective (fullyFaithful.{v}.map_injective
      ((cancel_epi (intervalTensorIso T).inv).1 ?_)), fun k ↦ ?_⟩
    · have := congrArg homSpaceCylinder h
      simpa only [hc] using this
    · obtain ⟨h, hh⟩ := fullyFaithful.{v}.map_surjective
        ((intervalTensorIso.{v} T).hom ≫ homSpaceCylinder k)
      have hh' : (intervalTensorIso.{v} T).inv ≫ uliftFunctor.{v}.map h = homSpaceCylinder k := by
        rw [hh, Iso.inv_hom_id_assoc]
      obtain ⟨f, hf⟩ := exists_homSpaceCylinder_eq h (x := a) (y := b)
        (fullyFaithful.{v}.map_injective (by
          rw [Functor.map_comp, ← lift_const_intervalTensorIso_inv, Category.assoc, hh']
          exact lift_const_zero_homSpaceCylinder k))
        (fullyFaithful.{v}.map_injective (by
          rw [Functor.map_comp, ← lift_const_intervalTensorIso_inv, Category.assoc, hh']
          exact lift_const_one_homSpaceCylinder k))
      exact ⟨f, homSpaceCylinder_injective (by simp only [hc, hf, hh'])⟩
  have : ∀ n, IsIso (Φ.app n) := fun n ↦ by
    rw [isIso_iff_bijective]
    obtain ⟨hi, hs⟩ := bij (stdSimplex.obj n.unop)
    have key : ∀ s : (homSpace X a b).obj n,
        yonedaEquiv ((simplexIso.{v} n.unop).inv ≫
          uliftFunctor.{v}.map (yonedaEquiv.symm s) ≫ Φ) = Φ.app n ⟨s⟩ := fun s ↦ by
      rw [← Category.assoc, yonedaEquiv_comp, yonedaEquiv_simplexIso_inv_map,
        Equiv.apply_symm_apply]
    constructor
    · rintro ⟨s⟩ ⟨t⟩ hst
      rw [← key, ← key] at hst
      exact congrArg ULift.up (yonedaEquiv.symm.injective
        (hi ((cancel_epi _).1 (yonedaEquiv.injective hst))))
    · intro z
      obtain ⟨f, hf⟩ := hs ((simplexIso.{v} n.unop).hom ≫ yonedaEquiv.symm z)
      refine ⟨⟨yonedaEquiv f⟩, ?_⟩
      simp only at hf
      rw [← key, Equiv.symm_apply_apply, hf, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
  have : IsIso Φ := NatIso.isIso_of_isIso_app _
  exact ⟨asIso Φ, hc⟩

/-- A mapping space of a lift is the lift of the mapping space. -/
theorem nonempty_homSpace_iso :
    Nonempty (uliftFunctor.{v}.obj (homSpace X a b) ≅
      homSpace (uliftFunctor.{v}.obj X) (ULift.up a) (ULift.up b)) :=
  let ⟨Φ, _⟩ := exists_homSpace_iso.{v} a b
  ⟨Φ⟩

end SSet.Ulift
