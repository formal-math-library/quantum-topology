import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImage
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

/-!
# Injective modules over the operators, on an étale cover

Differential operators extend uniquely along a formally étale map, and so act on the inverse image
of a module.  An injective module over the operators embeds into injective modules over the
operators of the members of an étale cover, so it is a retract of their product.  Properties that
pass to products and retracts may thus be checked on the cover.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Spencer.extendOperator`: the extension of operators.
* `SatakeTheory.CoarseFunctor.Spencer.exists_retraction`: the retraction.
-/

universe u

noncomputable section

open CategoryTheory DerivedGeometry DerivedGeometry.SmoothCrystals
open scoped TensorProduct

namespace SatakeTheory.CoarseFunctor.Spencer

section Extension

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S] [Algebra.FormallyEtale R S]

/-- Operators extend uniquely along a formally étale map. -/
theorem existsUnique_extension (P : differentialOperators k R) :
    ∃! Q : differentialOperators k S, ∀ r, Q.1 (algebraMap R S r) = algebraMap R S (P.1 r) := by
  obtain ⟨n, hn⟩ := P.2
  have hP : (IsScalarTower.toAlgHom k R S).toLinearMap ∘ₗ P.1 ∈ operators k R S :=
    (mem_operators k R S).2 ⟨0 + n, IsDifferentialOperatorLE.comp
      (fun r x => by simp [Algebra.smul_def]) hn⟩
  obtain ⟨Q, hQ, hQP⟩ := (restrictOperator_bijOn_operators (S := S)).surjOn hP
  refine ⟨⟨Q, (mem_operators k S S).1 hQ⟩, fun r => LinearMap.congr_fun hQP r,
    fun Q' hQ' => Subtype.ext ?_⟩
  refine (restrictOperator_bijOn_operators (k := k) (R := R)).injOn
    ((mem_operators k S S).2 Q'.2) hQ (LinearMap.ext fun r => ?_)
  exact (hQ' r).trans (LinearMap.congr_fun hQP r).symm

variable (k R S) in
/-- The extension of operators along a formally étale map. -/
def extendOperator : differentialOperators k R →+* differentialOperators k S where
  toFun P := (existsUnique_extension P).choose
  map_one' := ((existsUnique_extension 1).choose_spec.2 _ fun _ => rfl).symm
  map_zero' := ((existsUnique_extension 0).choose_spec.2 _ fun _ => (map_zero _).symm).symm
  map_add' P Q := ((existsUnique_extension (P + Q)).choose_spec.2 _ fun r => by
    refine (congrArg₂ (· + ·) ((existsUnique_extension (S := S) P).choose_spec.1 r)
      ((existsUnique_extension (S := S) Q).choose_spec.1 r)).trans (map_add _ _ _).symm).symm
  map_mul' P Q := ((existsUnique_extension (P * Q)).choose_spec.2 _ fun r => by
    refine (congrArg _ ((existsUnique_extension (S := S) Q).choose_spec.1 r)).trans
      ((existsUnique_extension (S := S) P).choose_spec.1 _)).symm

/-- The extension acts on the images of functions as the operator. -/
theorem extendOperator_algebraMap (P : differentialOperators k R) (r : R) :
    (extendOperator k R S P).1 (algebraMap R S r) = algebraMap R S (P.1 r) :=
  (existsUnique_extension P).choose_spec.1 r

/-- The extension is determined by its action on the images of functions. -/
theorem extendOperator_eq {P : differentialOperators k R} {Q : differentialOperators k S}
    (h : ∀ r, Q.1 (algebraMap R S r) = algebraMap R S (P.1 r)) : extendOperator k R S P = Q :=
  (existsUnique_extension P).unique (extendOperator_algebraMap P) h

end Extension

/-- An element of a module is zero if it is so in localisations near every prime. -/
theorem eq_zero_of_forall_tmul_eq_zero {C : Type u} [CommRing C] {f : PrimeSpectrum C → C}
    (hf : ∀ p, f p ∉ p.asIdeal) (M : Type u) [AddCommGroup M] [Module C M] (x : M)
    (hx : ∀ p, (1 : Localization.Away (f p)) ⊗ₜ[C] x = 0) : x = 0 := by
  by_contra hne
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal (LinearMap.ker (LinearMap.toSpanSingleton C M x))
    fun h => hne (by simpa using (h ▸ Submodule.mem_top :
      (1 : C) ∈ LinearMap.ker (LinearMap.toSpanSingleton C M x)))
  let q : PrimeSpectrum C := ⟨p, hp.isPrime⟩
  have hloc : IsLocalizedModule (Submonoid.powers (f q))
      (TensorProduct.mk C (Localization.Away (f q)) M 1) :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers (f q)) _ _).2
      (TensorProduct.isBaseChange C M (Localization.Away (f q)))
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := hloc.exists_of_eq (x₁ := x) (x₂ := 0)
    ((hx q).trans (map_zero _).symm)
  exact hf q (hp.isPrime.mem_of_pow_mem n (hle (by simpa [Submonoid.smul_def] using hn)))

attribute [local instance] functionsModule

section Retraction

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n, Module.Projective R (PrincipalParts k R n)]

variable (S : Type u) [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S]

/-- The map of a module to its inverse image. -/
def toInverseImage (M : ModuleCat.{u} (differentialOperators k R)) :
    M →+ (inverseImage k R S).obj M :=
  (TensorProduct.mk R S M 1).toAddMonoidHom

variable {S} [Algebra.FormallyEtale R S]

/-- The map to the inverse image commutes with operators and their extensions. -/
theorem toInverseImage_smul (M : ModuleCat.{u} (differentialOperators k R))
    (P : differentialOperators k R) (m : M) :
    toInverseImage S M (P • m) = extendOperator k R S P • toInverseImage S M m := by
  change (1 : S) ⊗ₜ[R] (P • m) =
    inducedAction M (mulOperator_smul M) (extendOperator k R S P) ((1 : S) ⊗ₜ[R] m)
  rw [inducedAction_tmul, show postcompose k R S (extendOperator k R S P)
      (1 ⊗ₜ[R] oneOperator k R) = 1 ⊗ₜ[R] ⟨P.1, (mem_operators k R R).2 P.2⟩ from
    transfer_ext fun r => by
      rw [contract_postcompose, contractOn_tmul, contractOn_tmul, ← Algebra.algebraMap_eq_smul_one,
        ← Algebra.algebraMap_eq_smul_one]
      exact extendOperator_algebraMap P r]
  rfl

variable {ι : Type u} {S : ι → Type u} [∀ i, CommRing (S i)] [∀ i, Algebra k (S i)]
  [∀ i, Algebra R (S i)] [∀ i, IsScalarTower k R (S i)] [∀ i, Algebra.FormallyEtale R (S i)]
  (hS : ∀ (M : Type u) [AddCommGroup M] [Module R M] (m : M),
    (∀ i, (1 : S i) ⊗ₜ[R] m = 0) → m = 0)

include hS in
/-- **An injective module over the operators is a retract of a product of injective modules over the
operators of an étale cover.** -/
theorem exists_retraction (I : ModuleCat.{u} (differentialOperators k R)) [Injective I] :
    ∃ J : ∀ i, ModuleCat.{u} (differentialOperators k (S i)), (∀ i, Injective (J i)) ∧
      ∃ (u : ∀ i, I →+ J i) (r : (∀ i, J i) →+ I),
        (∀ i P x, u i (P • x) = extendOperator k R (S i) P • u i x) ∧
        (∀ P x, r (fun i => extendOperator k R (S i) P • x i) = P • r x) ∧
        ∀ x, r (fun i => u i x) = x := by
  let J (i : ι) := Injective.under ((inverseImage k R (S i)).obj I)
  let u (i : ι) : I →+ J i := (Injective.ι ((inverseImage k R (S i)).obj I)).hom.toAddMonoidHom.comp
    (toInverseImage (S i) I)
  have hu (i P x) : u i (P • x) = extendOperator k R (S i) P • u i x :=
    (congrArg (Injective.ι ((inverseImage k R (S i)).obj I)).hom (toInverseImage_smul I P x)).trans
      ((Injective.ι ((inverseImage k R (S i)).obj I)).hom.map_smul _ _)
  let _ (i : ι) : Module (differentialOperators k R) (J i) :=
    Module.compHom (J i) (extendOperator k R (S i))
  let U : I ⟶ ModuleCat.of (differentialOperators k R) (∀ i, J i) := ModuleCat.ofHom
    { toFun := fun x i => u i x
      map_add' := fun x y => funext fun i => map_add (u i) x y
      map_smul' := fun P x => funext fun i => hu i P x }
  have hU : Mono U := (ModuleCat.mono_iff_injective U).2 <|
    (injective_iff_map_eq_zero U.hom).2 fun x hx => hS I x fun i =>
      (ModuleCat.mono_iff_injective (Injective.ι ((inverseImage k R (S i)).obj I))).1 inferInstance
        ((congrFun hx i).trans (map_zero _).symm)
  let r := Injective.factorThru (𝟙 I) U
  have hr : U ≫ r = 𝟙 I := Injective.comp_factorThru _ _
  exact ⟨J, fun i => inferInstance, u, r.hom.toAddMonoidHom, hu, fun P x => r.hom.map_smul P x,
    fun x => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hr) x⟩

end Retraction

end SatakeTheory.CoarseFunctor.Spencer
