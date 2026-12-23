import Canon.Lemmas.Subfactor.InnerProductBimoduleEquivalence
import Canon.Subfactor.UnitaryBimodFunctor

/-!
# Unitary functors to bimodules and unitary monoidal functors

A monoidal functor `G` from a monoidal category with a dagger to the bimodules of a class `K`
over an algebra with an involution is unitary for inner products `φ` on its values
(`Subfactor.IsUnitaryBimodFunctor`) exactly when its lift by `φ` to the category of the bimodules
of `K` with inner products, whose dagger is the adjoint, is a unitary monoidal functor of
categories with daggers (`TensorCat.IsUnitaryMonoidalFunctor`):
`Subfactor.isUnitaryBimodFunctor_iff_isUnitaryMonoidalFunctor_lift`.
-/

universe u v₁ u₁

open CategoryTheory MonoidalCategory TensorProduct MulOpposite TensorCat

namespace Subfactor

/-- A map of bimodules out of a tensor product over `A` preserves the inner products as soon as
it does so on classes of pure tensors. -/
theorem BimodPairing.apply_eq_tensor_of_tmul {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A]
    {X Y Z : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)} (φ : BimodPairing X) (ψ : BimodPairing Y)
    (χ : BimodPairing Z) (m : bimodTensor X Y ⟶ Z)
    (h : ∀ (x x' : X) (y y' : Y), χ (m.hom (bimodTensor.tmul x y))
      (m.hom (bimodTensor.tmul x' y')) = ψ y ((φ x x' ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • y'))
    (s t : bimodTensor X Y) : χ (m.hom s) (m.hom t) = BimodPairing.tensor φ ψ s t := by
  induction s using bimodTensor.induction with
  | h x y =>
    induction t using bimodTensor.induction with
    | h x' y' => exact (h x x' y y').trans (BimodPairing.tensor_tmul φ ψ x x' y y').symm
    | hadd t t' ht ht' =>
      rw [map_add, BimodPairing.map_add_right, BimodPairing.map_add_right, ht, ht']
  | hadd s s' hs hs' => rw [map_add, BimodPairing.map_add_left, BimodPairing.map_add_left, hs, hs']

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A]
  {U : Type u₁} [Category.{v₁} U] [Preadditive U] [Linear ℂ U] [MonoidalCategory U]
  [DaggerCategory U] {K : ObjectProperty (BimodCatB ℂ A)} [K.IsMonoidal]
  (G : U ⥤ K.FullSubcategory) [G.Monoidal]

/-- A monoidal functor to the bimodules of a class `K` is unitary for inner products `φ` on its
values exactly when `φ` is the family of inner products of a unitary lift of it as a functor to
all bimodules: the structure maps are isometric as soon as they are so on classes of pure tensors
and on the elements of the algebra. -/
theorem isUnitaryBimodFunctor_iff_exists_unitaryLift
    (φ : ∀ u, BimodPairing (G.obj u).obj.toModuleCat) :
    IsUnitaryBimodFunctor G φ ↔ ∃ L : UnitaryLift (G ⋙ K.ι), L.form = φ := by
  constructor
  · rintro ⟨hdag, hμ, hε⟩
    refine ⟨⟨φ, fun g y x => hdag g y x, fun c d s t => ?_, fun s t => ?_⟩, rfl⟩
    · exact BimodPairing.apply_eq_tensor_of_tmul (φ c) (φ d) (φ (c ⊗ d))
        (Functor.LaxMonoidal.μ (G ⋙ K.ι) c d) (hμ c d) s t
    · obtain ⟨a, rfl⟩ := (regularBimod.equiv ℂ A).surjective s
      obtain ⟨b, rfl⟩ := (regularBimod.equiv ℂ A).surjective t
      exact (hε a b).trans (BimodPairing.unit_apply a b).symm
  · rintro ⟨L, rfl⟩
    refine ⟨fun g y x => L.map_dagger g y x, fun u v x x' y y' => ?_, fun a b => ?_⟩
    · exact (L.μ_isometry u v _ _).trans (BimodPairing.tensor_tmul (L.form u) (L.form v) x x' y y')
    · exact (L.ε_isometry _ _).trans (BimodPairing.unit_apply a b)

omit [Preadditive U] [Linear ℂ U] [MonoidalCategory U] [DaggerCategory U] [K.IsMonoidal]
  [G.Monoidal] in
/-- The lift of a functor `G` to the bimodules of `K`, by inner products on its values, to the
bimodules with inner products is a factorisation of `G` through the functor that forgets the
inner products. -/
theorem FormBimod.lift_comp_ι_comp_forget (φ : ∀ u, BimodPairing (G.obj u).obj.toModuleCat) :
    FormBimod.lift K (G ⋙ K.ι) (fun u => (G.obj u).property) φ ⋙ FormBimod.forget K = G :=
  rfl

/-- **A functor to bimodules is unitary for inner products on its values exactly when its lift
to the bimodules with inner products is a unitary monoidal functor.** For a monoidal functor `G`
from a monoidal category with a dagger to the bimodules of a class `K` over an algebra with a
conjugate linear involution and inner products `φ` on its values, `G` is unitary for `φ` if and
only if the lift of `G` by `φ` to the category of the bimodules of `K` with inner products, with
the adjoint as the dagger, is a unitary monoidal functor: it commutes with the daggers, and its
structure isomorphisms are unitary. -/
theorem isUnitaryBimodFunctor_iff_isUnitaryMonoidalFunctor_lift [StarModule ℂ A]
    (φ : ∀ u, BimodPairing (G.obj u).obj.toModuleCat) :
    IsUnitaryBimodFunctor G φ ↔ IsUnitaryMonoidalFunctor
      (FormBimod.lift K (G ⋙ K.ι) (fun u => (G.obj u).property) φ) :=
  (isUnitaryBimodFunctor_iff_exists_unitaryLift G φ).trans
    (FormBimod.exists_unitaryLift_form_eq_iff K (G ⋙ K.ι) (fun u => (G.obj u).property) φ)

end Subfactor
