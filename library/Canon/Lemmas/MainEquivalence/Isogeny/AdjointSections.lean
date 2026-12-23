import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Canon.Lemmas.LanglandsSpectral.LS.GroupRestriction
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.CoadjointRestriction

/-!
# Differentials and functions on torsors along a homomorphism of groups

The differential of a homomorphism of groups is a map of their adjoint representations, equivariant
along the homomorphism.  A map of torsors along the homomorphism carries functions on the second
torsor to functions on the first, and this commutes with restriction.

## Main definitions

* `MainEquivalence.lieMap`: the differential, as a map of adjoint representations.
* `MainEquivalence.lieEquiv`: the inverse of a bijective differential.
* `MainEquivalence.totalAlong`: the functions on the second torsor as functions on the first.

## Main results

* `MainEquivalence.totalMap_comp_totalAlong`: it commutes with restriction.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  HopfAlgebra LanglandsStatement LanglandsSpectral
open scoped TensorProduct

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  (hφ : Function.Bijective (PointDerivation.map φ))

variable (φ) in
/-- The differential, as a map of adjoint representations. -/
def lieMap : adjointComodule k H₁ →ₗ[k] adjointComodule k H₂ :=
  (PointDerivation.map φ).toLinearMap

/-- The inverse of a bijective differential. -/
def lieEquiv : adjointComodule k H₂ ≃ₗ[k] adjointComodule k H₁ :=
  (LinearEquiv.ofBijective (lieMap φ) hφ).symm

/-- It is equivariant along the homomorphism. -/
theorem coact_lieEquiv (v : adjointComodule k H₂) :
    (AlgHom.id k H₁).toLinearMap.lTensor (adjointComodule k H₁)
        ((adjointComodule k H₁).coact (lieEquiv hφ v)) =
      (lieEquiv hφ).toLinearMap.rTensor H₁ ((φ : H₂ →ₐ[k] H₁).toLinearMap.lTensor
        (adjointComodule k H₂) ((adjointComodule k H₂).coact v)) := by
  obtain ⟨ξ, rfl⟩ := (lieEquiv hφ).symm.surjective v
  have h : (lieMap φ).rTensor H₁ ((adjointComodule k H₁).coact ξ) =
      (φ : H₂ →ₐ[k] H₁).toLinearMap.lTensor (adjointComodule k H₂)
        ((adjointComodule k H₂).coact ((lieEquiv hφ).symm ξ)) := rTensor_map_adjointCoact φ ξ
  have e : (lieEquiv hφ).toLinearMap ∘ₗ lieMap φ = LinearMap.id :=
    LinearMap.ext (LinearEquiv.ofBijective (lieMap φ) hφ).symm_apply_apply
  rw [← h, ← LinearMap.rTensor_comp_apply, e, LinearMap.rTensor_id, LinearEquiv.apply_symm_apply,
    AlgHom.toLinearMap_id, LinearMap.lTensor_id]

omit [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] in
/-- Functions on torsors map compatibly along both kinds of maps. -/
theorem totalPullback_square {Y Y' : Over (Spec (CommRingCat.of k))}
    {P' : SchemeTorsor (hopfGroup k H₁) Y} {P : SchemeTorsor (hopfGroup k H₂) Y}
    (w : TorsorMapAlong φ P' P) {f : Y' ⟶ Y} {Q' : SchemeTorsor (hopfGroup k H₁) Y'}
    {Q : SchemeTorsor (hopfGroup k H₂) Y'} (v : TorsorMapAlong φ Q' Q)
    (m' : SchemeTorsor.MapOver f Q' P') (m : SchemeTorsor.MapOver f Q P)
    (h : m'.hom ≫ w.hom = v.hom ≫ m.hom) (a : totalSections Y.hom P.proj.left ⊤) :
    totalPullback Y.hom Y'.hom P'.proj.left Q'.proj.left f.left (Over.w f) m'.hom.left
        (congrArg CommaMorphism.left m'.isPullback.w) ⊤
        (totalPullback Y.hom Y.hom P.proj.left P'.proj.left (𝟙 Y.left) (Category.id_comp _)
          w.hom.left w.left_proj ⊤ a) =
      totalPullback Y'.hom Y'.hom Q.proj.left Q'.proj.left (𝟙 Y'.left) (Category.id_comp _)
        v.hom.left v.left_proj ⊤
        (totalPullback Y.hom Y'.hom P.proj.left Q.proj.left f.left (Over.w f) m.hom.left
          (congrArg CommaMorphism.left m.isPullback.w) ⊤ a) :=
  overMap_square (z₁ := P'.proj.left ≫ Y.hom) (z₂ := Q.proj.left ≫ Y'.hom) w.hom.left
    (by rw [reassoc_of% w.left_proj]) m'.hom.left
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Y.hom)
      (congrArg CommaMorphism.left m'.isPullback.w)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w f)))))
    m.hom.left ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Y.hom)
      (congrArg CommaMorphism.left m.isPullback.w)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w f)))))
    v.hom.left (by rw [reassoc_of% v.left_proj]) (congrArg CommaMorphism.left h) _ _ _ _ a

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {D D' : PuncturedDiscData X}
  {P' : SchemeTorsor (hopfGroup k H₁) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
  {P : SchemeTorsor (hopfGroup k H₂) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
  (w : TorsorMapAlong φ P' P)

/-- Maps of modules that compose to the identity do so on sections. -/
theorem app_app_of_comp_eq_id {Y : Scheme.{u}} {M N : Y.Modules} {f : M ⟶ N} {g : N ⟶ M}
    (h : f ≫ g = 𝟙 M) (s : Γ(M, ⊤)) : g.app ⊤ (f.app ⊤ s) = s :=
  congrArg (fun f : M ⟶ M => f.app ⊤ s) h

/-- The functions on the second torsor as functions on the first. -/
def totalAlong : totalSections (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom
      P.proj.left ⊤ →ₐ[k]
    totalSections (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom P'.proj.left ⊤ :=
  totalPullback (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom _ P.proj.left
    P'.proj.left (𝟙 _) (Category.id_comp _) w.hom.left w.left_proj ⊤

variable {f : D ⟶ D'}
  {Q' : SchemeTorsor (hopfGroup k H₁) (testScheme (PuncturedDiscData.functionsFunctor.obj D'))}
  {Q : SchemeTorsor (hopfGroup k H₂) (testScheme (PuncturedDiscData.functionsFunctor.obj D'))}
  (v : TorsorMapAlong φ Q' Q)
  (m' : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) Q' P')
  (m : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) Q P)
  (h : m'.hom ≫ w.hom = v.hom ≫ m.hom)

omit [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] in
include h in
theorem totalMap_comp_totalAlong :
    (DiscSections.totalMap m').comp (totalAlong w) =
      (totalAlong v).comp (DiscSections.totalMap m) :=
  AlgHom.ext (totalPullback_square w v m' m h)

end MainEquivalence
