import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinnedDerivations
import Canon.Lemmas.SatakeTheory.PrincipalCentralizer

/-!
# Endomorphisms of a fibre functor that are vectors of the Lie algebra

Let `(S, β)` identify a category with representations of `Spec B` over the forgetful functor. An
endomorphism of the fibre functor that `β` carries to the action of a vector is a derivation, and
a vector that moves weight spaces by `a` in the values of a cocharacter `l` has degree `a` for it.

## Main results

* `SatakeTheory.isMonoidalDerivation_of_differential`: such endomorphisms are derivations.
* `SatakeTheory.mem_rhoEigenspace_of_shift`: the degree of a vector.
-/

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory CategoryTheory.FibreFunctor
  SatakePackage.CategoryTheory.FibreFunctor HopfAlgebra

open Functor.LaxMonoidal

open scoped TensorProduct

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance 50] LieAlgebra.toModule

variable {k : Type w} [Field k] {B : Type w} [CommRing B] [HopfAlgebra k B]

/-- A vector that moves the weight spaces of every representation by `a` in the values of `l`
has degree `a` for `l`. -/
theorem mem_rhoEigenspace_of_shift [CharZero k] {X : Type w} [AddCommGroup X]
    (φ : B →ₐc[k] AddMonoidAlgebra k X) (l : X →+ k) (a : k) (ξ : PointDerivation k B)
    (h : ∀ (V : FDComod k B) (χ : X), ∀ v ∈ FDComod.weightSpace φ V χ,
      PointDerivation.differential V ξ v ∈
        ⨆ (χ' : X) (_ : l χ' = l χ + a), FDComod.weightSpace φ V χ') :
    ξ ∈ rhoEigenspace φ l a := by
  refine Module.End.mem_eigenspace_iff.2 (eq_of_differential_eq fun V => ?_)
  change PointDerivation.differential V ⁅torusLie φ l, ξ⁆ = _
  rw [LieHom.map_lie, Ring.lie_def, map_smul]
  refine LinearMap.ext fun v => ?_
  have hv : v ∈ ⨆ χ, FDComod.weightSpace φ V χ := by
    rw [FDComod.iSup_weightSpace]; trivial
  induction hv using Submodule.iSup_induction' with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mem χ x hx =>
    have hT : ∀ (χ' : X), ∀ y ∈ FDComod.weightSpace φ V χ',
        PointDerivation.differential V (torusLie φ l) y = l χ' • y :=
      fun χ' y hy => V.lieAction_torusLie_of_mem hy l
    have key : PointDerivation.differential V (torusLie φ l) (PointDerivation.differential V ξ x) =
        (l χ + a) • PointDerivation.differential V ξ x := by
      have hle : (⨆ (χ' : X) (_ : l χ' = l χ + a), FDComod.weightSpace φ V χ') ≤
          (PointDerivation.differential V (torusLie φ l)).eigenspace (l χ + a) :=
        iSup₂_le fun χ' hχ' y hy => Module.End.mem_eigenspace_iff.2 (hχ' ▸ hT χ' y hy)
      exact Module.End.mem_eigenspace_iff.1 (hle (h V χ x hx))
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, key, hT χ x hx, map_smul,
      LinearMap.smul_apply, add_smul, add_sub_cancel_left]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (F : C ⥤ ModuleCat.{w} k) [F.Monoidal]
  {S : FDComod k B ⥤ C} [S.Monoidal] [S.EssSurj] (β : S ⋙ F ≅ FDComod.forgetModule)
  [β.hom.IsMonoidal]

/-- **An endomorphism of the fibre functor carried to the action of a vector is a derivation.** -/
theorem isMonoidalDerivation_of_differential (N : F ⟶ F) (ξ : PointDerivation k B)
    (hξ : ∀ (V : FDComod k B) (x : F.obj (S.obj V)), overEquiv F β V ((N.app (S.obj V)).hom x) =
      PointDerivation.differential V ξ (overEquiv F β V x)) :
    F.IsMonoidalDerivation N := by
  have hN : ∀ {Y Z : C} (f : Y ⟶ Z) (x : F.obj Y),
      (N.app Z).hom ((F.map f).hom x) = (F.map f).hom ((N.app Y).hom x) := fun f x =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (N.naturality f)) x
  constructor
  · have hinj : Function.Injective (F.map (ε S)).hom :=
      ((ModuleCat.mono_iff_injective _).1 inferInstance)
    refine hinj ((overEquiv F β (𝟙_ (FDComod k B))).injective ?_)
    rw [← hN, hξ, map_zero, map_zero]
    exact LinearMap.congr_fun (AffineGroup.infinitesimalAction_unitObj _) _
  · intro X Y x y
    obtain ⟨V, ⟨i⟩⟩ : ∃ V, Nonempty (S.obj V ≅ X) := ⟨_, ⟨S.objObjPreimageIso X⟩⟩
    obtain ⟨W, ⟨j⟩⟩ : ∃ W, Nonempty (S.obj W ≅ Y) := ⟨_, ⟨S.objObjPreimageIso Y⟩⟩
    obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (F.map i.hom)).1 inferInstance x
    obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective (F.map j.hom)).1 inferInstance y
    have hμ : ∀ (a : F.obj (S.obj V)) (b : F.obj (S.obj W)),
        (μ F X Y).hom ((F.map i.hom).hom a ⊗ₜ[k] (F.map j.hom).hom b) =
          (F.map (i.hom ⊗ₘ j.hom)).hom (tensorImage F _ _ a b) := fun a b =>
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (μ_natural F i.hom j.hom)) (a ⊗ₜ b)
    rw [hN i.hom, hN j.hom, hμ, hμ, hμ, hN, ← map_add]
    refine congrArg (F.map _).hom ?_
    have hinj : Function.Injective (F.map (μ S V W)).hom :=
      ((ModuleCat.mono_iff_injective _).1 inferInstance)
    refine hinj ((overEquiv F β (V ⊗ W)).injective ?_)
    rw [← hN, hξ, map_add, map_add, overEquiv_tensorImage, overEquiv_tensorImage,
      overEquiv_tensorImage, hξ, hξ]
    exact LinearMap.congr_fun (AffineGroup.infinitesimalAction_tensorObj V W _) _

end SatakePackage.SatakeTheory

end
