import Canon.DerivedGeometry.Representation.Complex
import Canon.Lemmas.Comodule.Cofree
import Canon.Lemmas.Comodule.Grothendieck

/-!
# Coinduced comodules

Restriction of comodules along a map of bialgebras `A → B` keeps colimits, so it has a right adjoint
coinduction. A comodule over `A` with injective restriction embeds into an injective comodule, the
coinduced one of its restriction.

## Main definitions

* `Comod.restriction`: restriction along a map of bialgebras, as a functor.

## Main results

* `Comod.exists_coinduced`: the embedding into the coinduced comodule.
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry
open scoped TensorProduct

namespace Comod

variable {k A B : Type u} [Field k] [CommRing A] [Bialgebra k A] [CommRing B] [Bialgebra k B]
  (ψ : A →ₐc[k] B)

/-- Restriction of comodules along a map of bialgebras. -/
def restriction : Comod.{u, u, u} k A ⥤ Comod.{u, u, u} k B where
  obj M := ComoduleComplex.restrictComod ψ M
  map {M N} f := ofHom (M := ComoduleComplex.restrictComod ψ M)
    (N := ComoduleComplex.restrictComod ψ N) (Hom.toLinearMap (M := M) (N := N) f)
    (LinearMap.ext fun v => (congrArg _ (Hom.comm_apply (M := M) (N := N) f v)).trans
      (ComoduleComplex.lTensor_rTensor _ _ _).symm)

/-- Restriction does not change the vector space. -/
def restrictionForget : restriction ψ ⋙ forget k B ≅ forget k A :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

instance : (restriction ψ).Faithful :=
  have : (restriction ψ ⋙ forget k B).Faithful := .of_iso (restrictionForget ψ).symm
  .of_comp _ (forget k B)

instance : PreservesColimitsOfSize.{u, u} (restriction ψ) := by
  have : PreservesColimitsOfSize.{u, u} (restriction ψ ⋙ forget k B) :=
    preservesColimits_of_natIso (restrictionForget ψ).symm
  have := reflectsColimits_of_reflectsIsomorphisms (G := forget k B)
  exact preservesColimits_of_reflects_of_preserves _ (forget k B)

instance : (restriction ψ).IsLeftAdjoint :=
  isLeftAdjoint_of_preservesColimits_of_isSeparating
    (isSeparator_separator (Comod.{u, u, u} k A)) _

instance : (restriction ψ).PreservesMonomorphisms where
  preserves f _ := (forget k B).mono_of_mono_map
    (inferInstanceAs (Mono ((forget k A).map f)))

/-- A comodule `N` over `A` whose restriction to `B` is injective embeds into an injective comodule
`I`, with a map `h` of comodules over `B` from `I` to `N` such that a vector of `I` is determined by
the values of `h` at its coefficients. -/
theorem exists_coinduced (N : Comod.{u, u, u} k A) [Injective ((restriction ψ).obj N)] :
    ∃ (I : Comod.{u, u, u} k A) (i : N ⟶ I) (h : I →ₗ[k] N), Mono i ∧ Injective I ∧
      (∀ v, (ψ : A →ₗ[k] B).lTensor N (N.coact (h v)) =
        h.rTensor B ((ψ : A →ₗ[k] B).lTensor I (I.coact v))) ∧
      Function.Injective (h.rTensor A ∘ₗ I.coact) := by
  let adj := Adjunction.ofIsLeftAdjoint (restriction ψ)
  let I := (restriction ψ).rightAdjoint.obj ((restriction ψ).obj N)
  let h := adj.counit.app ((restriction ψ).obj N)
  let h' : (forget k A).obj I ⟶ (forget k A).obj N := (forget k B).map h
  refine ⟨I, adj.unit.app N, h'.hom, inferInstance, adj.map_injective _ inferInstance,
    Hom.comm_apply h, ?_⟩
  let f : I ⟶ (cofree k A).obj ((forget k A).obj N) := (forgetCofreeAdj k A).homEquiv _ _ h'
  have hf : Mono f := by
    refine ⟨fun {M} a b hab => ?_⟩
    have := congrArg ((forgetCofreeAdj k A).homEquiv _ _).symm hab
    rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_left_symm,
      Equiv.symm_apply_apply] at this
    have : (restriction ψ).map a ≫ h = (restriction ψ).map b ≫ h := (forget k B).map_injective this
    refine (adj.homEquiv _ _).symm.injective ?_
    simpa [Adjunction.homEquiv_counit] using this
  have hf' : Hom.toLinearMap f = h'.hom.rTensor A ∘ₗ I.coact := by
    have : f = coactHom k A I ≫ (cofree k A).map h' := Adjunction.homEquiv_unit _ _ _ _
    rw [this, toLinearMap_comp, toLinearMap_coactHom]
    rfl
  exact fun v w hvw => (ModuleCat.mono_iff_injective ((forget k A).map f)).1 inferInstance
    ((LinearMap.congr_fun hf' v).trans (hvw.trans (LinearMap.congr_fun hf' w).symm))

end Comod
