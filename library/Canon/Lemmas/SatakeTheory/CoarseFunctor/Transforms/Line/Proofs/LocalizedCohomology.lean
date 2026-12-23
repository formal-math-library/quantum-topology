import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartModule
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.InverseImageUnit

/-!
# Derived inverse images along localisations

Along a localisation of algebras the derived inverse image of a complex of modules over the
operators has the localisations of the cohomology modules as its cohomology modules.

## Main definitions and results

* `SatakeTheory.Transforms.IsOperatorLocalization`: localisations of modules over the operators.
* `SatakeTheory.Transforms.exists_isOperatorLocalization`: the cohomology modules.
-/

noncomputable section

universe u

open CategoryTheory Limits TensorProduct DerivedGeometry DerivedGeometry.SmoothCrystals
open DerivedCategory SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.Transforms

variable {k A B : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- A map from a module over the operators of `A` that is its localisation at an element `a`, along
the map `f` from `A` to the localisation. -/
structure IsOperatorLocalization (f : A →ₐ[k] B) (a : A)
    {M : ModuleCat.{u} (differentialOperators k A)} {N : ModuleCat.{u} (differentialOperators k B)}
    (u : M →+ N) : Prop where
  mulOperator_smul (b : A) (x : M) : u ((mulOperator b : differentialOperators k A) • x) =
    (mulOperator (f b) : differentialOperators k B) • u x
  derivOperator_smul {n m : ℕ} (c : CoordinateSystem k A (Fin n)) (e : CoordinateSystem k B (Fin m))
    (j : Fin m) (x : M) : e.derivOperator j • u x =
      ∑ l, (mulOperator (e.deriv j (f (c.coord l))) : differentialOperators k B) •
        u (c.derivOperator l • x)
  exists_eq_zero (x : M) : u x = 0 →
    ∃ n : ℕ, (mulOperator (a ^ n) : differentialOperators k A) • x = 0
  exists_eq (y : N) : ∃ (n : ℕ) (x : M),
    (mulOperator (f (a ^ n)) : differentialOperators k B) • y = u x

attribute [local instance] functionsModule

variable [Algebra.Smooth k A]

theorem isOperatorLocalization_unitMap [Algebra A B] [IsScalarTower k A B] (a : A)
    [IsLocalization.Away a B] {M : ModuleCat.{u} (differentialOperators k A)}
    {N : ModuleCat.{u} (differentialOperators k B)} (v : (inverseImage k A B).obj M ≅ N) :
    IsOperatorLocalization (IsScalarTower.toAlgHom k A B) a (unitMap v) := by
  have h : IsLocalizedModule (Submonoid.powers a) (TensorProduct.mk A B M 1) :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers a) B _).2
      (TensorProduct.isBaseChange A M B)
  refine ⟨unitMap_mulOperator_smul v, fun c e => derivOperator_smul_unitMap v c e, fun x hx => ?_,
    fun y => ?_⟩
  · have h1 : inverseImageUnit B M x = inverseImageUnit B M 0 := v.toLinearEquiv.injective
      (hx.trans (map_zero (unitMap v)).symm)
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := h.exists_of_eq h1
    exact ⟨n, hn.trans (smul_zero _)⟩
  · obtain ⟨z, rfl⟩ := v.toLinearEquiv.surjective y
    obtain ⟨⟨x, _, n, rfl⟩, hx⟩ := h.surj (toTensor M z)
    refine ⟨n, x, (v.toLinearEquiv.map_smul _ _).symm.trans (congrArg v.hom.hom ?_)⟩
    refine (inducedAction_mulOperator M (mulOperator_smul M) _ _).trans (Eq.trans ?_ hx)
    exact algebraMap_smul B (a ^ n) (toTensor M z)

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Cohomology modules of a derived inverse image along a localisation** are the localisations of
those of the complex. -/
theorem exists_isOperatorLocalization (f : A →ₐ[k] B) (a : A)
    (hf : letI := f.toRingHom.toAlgebra; IsLocalization.Away a B) (i : ℤ) :
    ∃ u : ∀ K : DerivedCategory (ModuleCat.{u} (differentialOperators k A)),
        (homologyFunctor (ModuleCat.{u} (differentialOperators k A)) i).obj K →+
          (homologyFunctor (ModuleCat.{u} (differentialOperators k B)) i).obj
            ((derivedPullback f).obj K),
      (∀ K L (g : K ⟶ L) x, u L ((homologyFunctor _ i).map g x) =
        (homologyFunctor _ i).map ((derivedPullback f).map g) (u K x)) ∧
      ∀ K, IsOperatorLocalization f a (u K) := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  have := hf
  have : Module.Flat A B := IsLocalization.flat B (Submonoid.powers a)
  obtain ⟨_, _⟩ := preservesFiniteLimits_colimits_inverseImage (k := k) (R := A) (S := B)
  obtain ⟨d⟩ := IsDerivedInverseImage.nonempty_iso_mapDerivedCategory
    (isInverseImageAlong_derivedPullback f)
  let v : homologyFunctor _ i ⋙ inverseImage k A B ≅ derivedPullback f ⋙ homologyFunctor _ i :=
    ((inverseImage k A B).mapDerivedHomologyIso i).symm ≪≫ Functor.isoWhiskerRight d.symm _
  exact ⟨fun K => unitMap (v.app K), fun K L g x => congrArg
    (fun h => h.hom (inverseImageUnit B ((homologyFunctor _ i).obj K) x)) (v.hom.naturality g),
      fun K => isOperatorLocalization_unitMap a (v.app K)⟩

end SatakeTheory.Transforms
