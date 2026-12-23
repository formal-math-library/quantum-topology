/-
The category of a quantum group at the root of unity `exp(πi/(dκ))`: transport of the ribbon
structure, of modularity, of the simple objects and of the rank from the tilting modules modulo
negligible morphisms.
-/
import Canon.Lemmas.Tilting.Modular.RootOfUnity
import Canon.Lemmas.Tilting.QuantumGroupFusion
import Canon.Lemmas.Tilting.Ribbon.Structure
import Canon.TensorCat.Modular
import Canon.TensorCat.QuotientBraided
import Canon.TensorCat.QuotientPivotal
import Canon.Lemmas.Tilting.Ribbon.QuantumGroup
import Canon.Tilting.QuantumGroupRibbon

/-!
# The category of a quantum group at `q = exp(πi/(dκ))` is modular

`Tilting.quantumGroupCategory C ζ` is a quotient of the category of tensor products of tilting
modules by the largest tensor ideal of negligible morphisms.  For a Cartan datum of finite type
over `ℂ` it is the quotient of the tilting modules by all negligible morphisms
(`Canon.Lemmas.Tilting.QuantumGroupFusion`), so what is known of that quotient holds for it.
This file carries over the braiding and the twist of the R-matrix with the modularity of the
quotient, and specialises the fusion category of the Weyl alcove to the root of unity
`q = s ^ D`, `s = exp(πi/(dκD))`, for which `q ^ 2` has order `dκ`.

* `Tilting.exists_isModular_quotient_of_eq_isTilting`: the transport, for a class of
  representations equal to the tilting modules and a tensor ideal equal to the negligible one.
* `Tilting.quantumGroupCategory.exists_isRMatrixRibbon_isModular_of`: if the tilting modules
  modulo negligible morphisms are modular for the braiding and the twist of the R-matrix, then
  the category of the quantum group has a braiding, duals and a twist that are those of the
  R-matrix (`Tilting.quantumGroupCategory.IsRMatrixRibbon`) for which it is modular.
* `Tilting.quantumGroupCategory.isFusion_of_eq_exp`: at `q = exp(πi/(dκ))`, `κ` at least the
  dual Coxeter number, the category is a fusion category whose simple objects are the classes
  of the indecomposable tilting modules of the alcove at `dκ`.
-/

universe v

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- Transport of the modular structure of the tilting modules modulo negligible morphisms.
Let `C` be a Cartan datum of finite type and suppose that the tilting modules at `q = s ^ D`
have a braiding and an automorphism `θ` of the identity functor that are their ribbon structure
(`Tilting.IsRibbonStructure`: the braiding of the R-matrix and its twist), for which the
quotient by the negligible morphisms is modular.  Then, for every class `P` of representations
equal to the class of tilting modules and every tensor ideal `J` of the full subcategory on `P`
whose members are the morphisms negligible for the quantum trace, the quotient by `J` has a
braiding, right duals and an automorphism of the identity functor which are the classes of the
braidings and twists of the R-matrix, and for which it is modular. -/
theorem exists_isModular_quotient_of_eq_isTilting [Fact C.IsFiniteType] (s : ℂˣ)
    [BraidedCategory (isTilting C (s ^ C.index)).FullSubcategory]
    (θ : 𝟭 (isTilting C (s ^ C.index)).FullSubcategory ≅
      𝟭 (isTilting C (s ^ C.index)).FullSubcategory)
    (hθ : IsRibbonStructure C s (fun X Y => β_ X Y) θ)
    (hmod : TensorCat.IsModular ℂ (TensorIdeal.Quotient.natIsoId
      (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory) θ))
    (P : ObjectProperty (Hopf.FDRep ℂ (RestrictedUq (RootDatum.rootLattice C) ℂ (s ^ C.index))))
    [P.IsMonoidal] (hP : P = isTilting C (s ^ C.index)) (J : TensorIdeal ℂ P.FullSubcategory)
    (hJ : ∀ (X Y : P.FullSubcategory) (f : X ⟶ Y),
      f ∈ J.hom X Y ↔ ∀ g : Y ⟶ X, Hopf.quantumTraceB X.obj.ρ
        (RestrictedUq.K (RootDatum.rootLattice C) ℂ (s ^ C.index) C.twoRho) (f ≫ g).hom.1 = 0) :
    ∃ (_ : BraidedCategory J.Quotient) (_ : RightRigidCategory J.Quotient)
      (θ : 𝟭 J.Quotient ≅ 𝟭 J.Quotient),
      (∀ w : List I, C.IsLongestWord w → ∀ X Y : P.FullSubcategory,
        (∃ b : X ⊗ Y ⟶ Y ⊗ X, b.hom.1 = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w ∧
          (β_ (J.quotientFunctor.obj X) (J.quotientFunctor.obj Y)).hom =
            J.quotientFunctor.map b) ∧
        ∃ t : X ⟶ X, t.hom.1 = RestrictedUq.twist C s X.obj.ρ w ∧
          θ.hom.app (J.quotientFunctor.obj X) = J.quotientFunctor.map t) ∧
      TensorCat.IsModular ℂ θ := by
  subst hP
  obtain rfl := eq_negligible_of_forall_mem_iff_trace_comp_eq_zero C (s ^ C.index) J hJ
  refine ⟨inferInstance, inferInstance, TensorIdeal.Quotient.natIsoId _ θ, fun w hw X Y => ?_,
    hmod⟩
  exact ⟨⟨(β_ X Y).hom, hθ.braiding_hom_val hw X Y, rfl⟩, ⟨θ.hom.app X, hθ.twist_hom_val hw X, rfl⟩⟩

/-- **The category of a quantum group inherits the modular structure of the tilting modules.**
Let `C` be a Cartan datum of finite type and suppose that the tilting modules at `q = s ^ D`
have a braiding and an automorphism `θ` of the identity functor that are their ribbon structure
(`Tilting.IsRibbonStructure`), for which the quotient by the negligible morphisms is modular.
Then `Tilting.quantumGroupCategory C q` has a
braiding, right duals and an automorphism of its identity functor that are the ribbon structure
of the R-matrix, for which it is a modular category. -/
theorem quantumGroupCategory.exists_isRMatrixRibbon_isModular_of [Fact C.IsFiniteType] (s : ℂˣ)
    [BraidedCategory (isTilting C (s ^ C.index)).FullSubcategory]
    (θ : 𝟭 (isTilting C (s ^ C.index)).FullSubcategory ≅
      𝟭 (isTilting C (s ^ C.index)).FullSubcategory)
    (hθ : IsRibbonStructure C s (fun X Y => β_ X Y) θ)
    (hmod : TensorCat.IsModular ℂ (TensorIdeal.Quotient.natIsoId
      (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory) θ)) :
    ∃ (_ : BraidedCategory (quantumGroupCategory C (s ^ C.index)))
      (_ : RightRigidCategory (quantumGroupCategory C (s ^ C.index)))
      (θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))),
      quantumGroupCategory.IsRMatrixRibbon C s θ ∧ TensorCat.IsModular ℂ θ := by
  have hC : C.IsFiniteType := Fact.out
  obtain ⟨b, r, θ', hw, hmod'⟩ := exists_isModular_quotient_of_eq_isTilting C s θ hθ hmod
    (quantumGroupCategory.tilting C (s ^ C.index))
    (quantumGroupCategory.tilting_eq_isTilting_of_isFiniteType C (s ^ C.index) hC)
    (quantumGroupCategory.negligible C (s ^ C.index)) fun _ _ f =>
      quantumGroupCategory.mem_negligible_iff_forall_trace_comp_eq_zero C (s ^ C.index) hC f
  exact ⟨b, r, θ', quantumGroupCategory.isRMatrixRibbon_of_forall C s (b := b) hC hw, hmod'⟩

/-- **The fusion category of a quantum group at `q = exp(πi/(dκ))`.**  Let `C` be the Cartan
datum of a simple Lie algebra with lacing number `d` and index `D`, let `κ` be at least the
dual Coxeter number and `s = exp(πi/(dκD))`, so that `q = s ^ D = exp(πi/(dκ))`.  Then
`Tilting.quantumGroupCategory C q` is a fusion category; for every weight `x` of the Weyl
alcove at `dκ` there is an indecomposable tilting module of highest weight `x`, and the class of
such a module is simple; the classes for two different weights of the alcove are not
isomorphic; and every simple object is isomorphic to one of these classes. -/
theorem quantumGroupCategory.isFusion_of_eq_exp (hC : C.IsSimple) {κ : ℕ}
    (hκ : C.dualCoxeterNumber ≤ κ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index))) :
    TensorCat.IsFusion ℂ (quantumGroupCategory C (s ^ C.index)) ∧
      (∀ x ∈ C.alcove (C.lacingNumber * κ),
        (∃ T : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory,
          IsIndecomposableTilting C (s ^ C.index) x T.obj) ∧
        ∀ T : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory,
          IsIndecomposableTilting C (s ^ C.index) x T.obj →
          Simple ((quantumGroupCategory.functor C (s ^ C.index)).obj T)) ∧
      (∀ x ∈ C.alcove (C.lacingNumber * κ), ∀ y ∈ C.alcove (C.lacingNumber * κ),
        ∀ T T' : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory,
        IsIndecomposableTilting C (s ^ C.index) x T.obj →
        IsIndecomposableTilting C (s ^ C.index) y T'.obj →
        Nonempty ((quantumGroupCategory.functor C (s ^ C.index)).obj T ≅
          (quantumGroupCategory.functor C (s ^ C.index)).obj T') → x = y) ∧
      ∀ X : quantumGroupCategory C (s ^ C.index), Simple X →
        ∃ x ∈ C.alcove (C.lacingNumber * κ),
          ∃ T : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory,
            IsIndecomposableTilting C (s ^ C.index) x T.obj ∧
              Nonempty (X ≅ (quantumGroupCategory.functor C (s ^ C.index)).obj T) := by
  have hord := (orderOf_of_eq_exp C hC hκ hs).2
  have h := quantumGroupCategory.isFusion C (s ^ C.index) hC
    (fun hn => absurd (hord ▸ Dvd.intro κ rfl) hn)
    (fun _ => by rw [hord, Nat.mul_div_cancel_left κ hC.lacingNumber_pos]; exact hκ)
  rw [hord] at h
  exact h

end Tilting
