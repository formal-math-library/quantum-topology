import Canon.DerivedGeometry.DifferentialOperator
import Mathlib.Algebra.Category.ModuleCat.Algebra

/-!
# Exterior products of modules over the operators

Let `D` be an algebra with maps from algebras `R` and `S`, for example their tensor product. A
functor of two variables with values in modules over the differential operators of `D` is the
exterior product of functors with values in modules over the operators of `R` and of `S`, if its
values are their tensor products over the ground field, with the operators of the factors.

## Main definition

* `DerivedGeometry.IsExteriorProduct`: exterior products of functors.

## Main results

* `DerivedGeometry.IsExteriorProduct.of_iso`, `DerivedGeometry.IsExteriorProduct.of_comp`: they are
  invariant under isomorphisms of functors and equivalences.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct ModuleCat

namespace DerivedGeometry

variable {k R S D : Type u} [Field k] [CommRing R] [CommRing S] [CommRing D] [Algebra k R]
  [Algebra k S] [Algebra k D] {𝒜 𝒜' ℬ ℬ' : Type*} [Category* 𝒜] [Category* 𝒜'] [Category* ℬ]
  [Category* ℬ'] (φ : R →ₐ[k] D) (ψ : S →ₐ[k] D)
  (U : 𝒜 ⥤ ModuleCat.{u} (differentialOperators k R))
  (V : ℬ ⥤ ModuleCat.{u} (differentialOperators k S))
  (T : 𝒜 × ℬ ⥤ ModuleCat.{u} (differentialOperators k D))

/-- The values of `T` are the tensor products of those of `U` and `V`, naturally and with the
operators of the factors. -/
def IsExteriorProduct : Prop :=
  ∃ e : ∀ X : 𝒜 × ℬ, U.obj X.1 ⊗[k] V.obj X.2 ≃+ T.obj X,
    (∀ ⦃X Y⦄ (f : X ⟶ Y) x y, (T.map f).hom (e X (x ⊗ₜ y)) =
      e Y ((U.map f.1).hom x ⊗ₜ (V.map f.2).hom y)) ∧
    ∀ (X) (P : differentialOperators k R) (Q : differentialOperators k S)
      (L : differentialOperators k D), (∀ r s, (L : Module.End k D) (φ r * ψ s) =
        φ ((P : Module.End k R) r) * ψ ((Q : Module.End k S) s)) →
          ∀ x y, L • e X (x ⊗ₜ y) = e X ((P • x) ⊗ₜ (Q • y))

namespace IsExteriorProduct

variable {φ ψ U V T}

/-- Composites with functors of the variables. -/
theorem comp (h : IsExteriorProduct φ ψ U V T) (G : 𝒜' ⥤ 𝒜) (H : ℬ' ⥤ ℬ) :
    IsExteriorProduct φ ψ (G ⋙ U) (H ⋙ V) (G.prod H ⋙ T) := by
  obtain ⟨e, h1, h2⟩ := h
  exact ⟨fun X => e ((G.prod H).obj X), fun X Y f => h1 ((G.prod H).map f),
    fun X => h2 ((G.prod H).obj X)⟩

/-- An isomorphism of modules over the operators is linear over the ground field. -/
def isoLinearEquiv {M N : ModuleCat.{u} (differentialOperators k R)} (i : M ≅ N) : M ≃ₗ[k] N :=
  i.toLinearEquiv.restrictScalars k

/-- **Isomorphic functors.** -/
theorem of_iso (h : IsExteriorProduct φ ψ U V T)
    {U' : 𝒜 ⥤ ModuleCat.{u} (differentialOperators k R)}
    {V' : ℬ ⥤ ModuleCat.{u} (differentialOperators k S)}
    {T' : 𝒜 × ℬ ⥤ ModuleCat.{u} (differentialOperators k D)} (i : U ≅ U') (j : V ≅ V')
    (t : T ≅ T') : IsExteriorProduct φ ψ U' V' T' := by
  obtain ⟨e, h1, h2⟩ := h
  refine ⟨fun X => ((TensorProduct.congr (isoLinearEquiv (i.app X.1))
    (isoLinearEquiv (j.app X.2))).symm.toAddEquiv.trans (e X)).trans
      (t.app X).toLinearEquiv.toAddEquiv, fun X Y f x y => ?_, fun X P Q L h x y => ?_⟩
  · change (T'.map f).hom ((t.hom.app X).hom (e X ((i.inv.app X.1).hom x ⊗ₜ
      (j.inv.app X.2).hom y))) = (t.hom.app Y).hom (e Y ((i.inv.app Y.1).hom _ ⊗ₜ
        (j.inv.app Y.2).hom _))
    have h3 := ConcreteCategory.congr_hom (t.hom.naturality f)
      (e X ((i.inv.app X.1).hom x ⊗ₜ (j.inv.app X.2).hom y))
    have h4 := ConcreteCategory.congr_hom (i.inv.naturality f.1) x
    have h5 := ConcreteCategory.congr_hom (j.inv.naturality f.2) y
    refine h3.symm.trans (congrArg (t.hom.app Y).hom ((h1 f _ _).trans ?_))
    exact congrArg (e Y) (congrArg₂ (· ⊗ₜ[k] ·) h4.symm h5.symm)
  · change L • (t.hom.app X).hom (e X ((i.inv.app X.1).hom x ⊗ₜ (j.inv.app X.2).hom y)) =
      (t.hom.app X).hom (e X ((i.inv.app X.1).hom (P • x) ⊗ₜ (j.inv.app X.2).hom (Q • y)))
    rw [← map_smul, h2 X P Q L h, map_smul, map_smul]

/-- **Equivalences** of the variables. -/
theorem of_comp {G : 𝒜' ⥤ 𝒜} {H : ℬ' ⥤ ℬ} [G.IsEquivalence] [H.IsEquivalence]
    (h : IsExteriorProduct φ ψ (G ⋙ U) (H ⋙ V) (G.prod H ⋙ T)) : IsExteriorProduct φ ψ U V T :=
  (h.comp G.inv H.inv).of_iso (Functor.isoWhiskerRight G.asEquivalence.counitIso U)
    (Functor.isoWhiskerRight H.asEquivalence.counitIso V)
    (Functor.isoWhiskerRight
      (NatIso.prod G.asEquivalence.counitIso H.asEquivalence.counitIso) T)

end IsExteriorProduct

end DerivedGeometry

end
