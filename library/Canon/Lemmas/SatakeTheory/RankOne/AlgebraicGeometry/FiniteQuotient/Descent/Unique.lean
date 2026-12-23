import Canon.Lemmas.SatakeTheory.RankOne.AlgebraicGeometry.FiniteQuotient.Descent.Effective

/-!
# Uniqueness of the descended module

A quasi-coherent module on the quotient by a free action whose inverse image is equivariantly
isomorphic to a linearised module is the invariant module, by a unique isomorphism.
-/

universe u

open CategoryTheory TopologicalSpace TensorProduct

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}}

/-- A map of quasi-coherent modules is bijective over an affine open if its inverse image is
bijective over an affine open faithfully flat over it. -/
theorem bijective_app_of_bijective_pullback_map (f : X ⟶ Y) {N N' : Y.Modules} [N.IsQuasicoherent]
    [N'.IsQuasicoherent] (a : N ⟶ N') {U : Y.Opens} {V : X.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (h : V ≤ f ⁻¹ᵁ U) (hf : (f.appLE U V h).hom.FaithfullyFlat)
    (ha : Function.Bijective (((pullback f).map a).app V)) : Function.Bijective (a.app U) := by
  let := (f.appLE U V h).hom.toAlgebra
  have : Module.FaithfullyFlat Γ(Y, U) Γ(X, V) := hf
  let : Module Γ(Y, U) Γ((pullback f).obj N, V) := Module.compHom _ (f.appLE U V h).hom
  let : Module Γ(Y, U) Γ((pullback f).obj N', V) := Module.compHom _ (f.appLE U V h).hom
  have : IsScalarTower Γ(Y, U) Γ(X, V) Γ((pullback f).obj N, V) :=
    .of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower Γ(Y, U) Γ(X, V) Γ((pullback f).obj N', V) :=
    .of_algebraMap_smul fun _ _ => rfl
  have hN := isBaseChangeMap_pullbackSection f N hU hV h
  have hN' := isBaseChangeMap_pullbackSection f N' hU hV h
  let p : Γ(N, U) →ₗ[Γ(Y, U)] Γ((pullback f).obj N, V) :=
    { toFun := pullbackSectionHom f N h, map_add' := map_add _, map_smul' := hN.map_smul }
  let p' : Γ(N', U) →ₗ[Γ(Y, U)] Γ((pullback f).obj N', V) :=
    { toFun := pullbackSectionHom f N' h, map_add' := map_add _, map_smul' := hN'.map_smul }
  let e := (hN.isBaseChange rfl p fun _ => rfl).equiv
  let e' := (hN'.isBaseChange rfl p' fun _ => rfl).equiv
  let l : Γ(N, U) →ₗ[Γ(Y, U)] Γ(N', U) :=
    { toFun := a.app U, map_add' := map_add _, map_smul' := Hom.app_smul a }
  let b : Γ((pullback f).obj N, V) →ₗ[Γ(X, V)] Γ((pullback f).obj N', V) :=
    { toFun := ((pullback f).map a).app V, map_add' := map_add _, map_smul' := Hom.app_smul _ }
  have key (t : Γ(X, V) ⊗[Γ(Y, U)] Γ(N, U)) : b (e t) = e' (l.lTensor _ t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul s m =>
      rw [LinearMap.lTensor_tmul, IsBaseChange.equiv_tmul, IsBaseChange.equiv_tmul]
      exact (b.map_smul s (p m)).trans (congrArg (s • ·) (pullbackSection_naturality a h m))
  refine (Module.FaithfullyFlat.lTensor_bijective_iff_bijective Γ(Y, U) Γ(X, V) l).1 ?_
  refine (Function.Bijective.of_comp_iff' e'.bijective _).1 ?_
  exact (funext key : b ∘ e = e' ∘ l.lTensor Γ(X, V)) ▸ ha.comp e.bijective

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules
