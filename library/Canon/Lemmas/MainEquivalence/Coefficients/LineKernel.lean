import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.DerivedTransfer
import Canon.Lemmas.MainEquivalence.Coefficients.KernelCone
import Canon.Lemmas.MainEquivalence.Coefficients.LineOperators
import Canon.Lemmas.RingTheory.CentralQuotientExt.Reduce

/-!
# Maps out of the transfer module of an affine line

Let `B` be the ring of polynomials in one variable over a `k`-algebra `S`, where `k` has
characteristic zero. The maps from the transfer module of `S → B` to a module over the operators of
`B` are the elements killed by the derivative along the variable. This derivative is surjective on
injective modules. So the derived functor of these maps is the complex of the derivative.

## Main definitions and results

* `DerivedGeometry.scalarTransformation`: a scalar that commutes with a ring acts on its modules.
-/

universe u

noncomputable section

open BalancedTensorProduct CategoryTheory Limits MulOpposite
open SatakeTheory.CoarseFunctor.Spencer (relativeOperator)

section Cyclic

variable {D : Type u} [Ring D] {d : D}

/-- Maps out of a cyclic module whose relations are the multiples of one element. -/
theorem exists_linearMap_eq_of_smul_eq_zero {T : Type*} [AddCommGroup T] [Module D T] {e : T}
    (he : ∀ t : T, ∃ P : D, P • e = t) (hd : ∀ P : D, P • e = 0 → ∃ Q, P = Q * d) {N : Type*}
    [AddCommGroup N] [Module D N] {x : N} (hx : d • x = 0) : ∃ φ : T →ₗ[D] N, φ e = x := by
  let p := LinearMap.toSpanSingleton D T e
  have h : LinearMap.ker p ≤ LinearMap.ker (LinearMap.toSpanSingleton D N x) := fun P hP => by
    obtain ⟨Q, rfl⟩ := hd P hP
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, mul_smul, hx, smul_zero]
  refine ⟨(LinearMap.ker p).liftQ _ h ∘ₗ (p.quotKerEquivOfSurjective he).symm.toLinearMap, ?_⟩
  have h' : e = p.quotKerEquivOfSurjective he (Submodule.Quotient.mk 1) := (one_smul _ _).symm
  conv_lhs => rw [h']
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact one_smul _ x

/-- An element that can be cancelled on the right acts surjectively on injective modules. -/
theorem exists_smul_eq_of_injective (hd : ∀ P : D, P * d = 0 → P = 0) (N : ModuleCat.{u} D)
    [Injective N] (x : N) : ∃ y : N, d • y = x := by
  let f : ModuleCat.of D D ⟶ ModuleCat.of D D := ModuleCat.ofHom (LinearMap.toSpanSingleton D D d)
  have : Mono f := (ModuleCat.mono_iff_injective f).2
    ((injective_iff_map_eq_zero (LinearMap.toSpanSingleton D D d)).2 hd)
  let g : ModuleCat.of D D ⟶ N := ModuleCat.ofHom (LinearMap.toSpanSingleton D N x)
  refine ⟨Injective.factorThru g f 1, ?_⟩
  have h : Injective.factorThru g f (f 1) = g 1 :=
    ConcreteCategory.congr_hom (Injective.comp_factorThru g f) 1
  rw [← map_smul]
  exact (congrArg _ ((mul_one d).trans (one_mul d).symm)).trans (h.trans (one_smul D x))

end Cyclic

namespace DerivedGeometry

/-- A scalar that commutes with the image of a ring acts on the modules over this ring. -/
def scalarTransformation {R R' : Type*} [Ring R] [Ring R'] (ρ : R →+* R') (q : R')
    (hq : ∀ r, Commute (ρ r) q) :
    ModuleCat.restrictScalars.{u} ρ ⟶ ModuleCat.restrictScalars ρ where
  app N := ModuleCat.ofHom (X := (ModuleCat.restrictScalars ρ).obj N)
    (Y := (ModuleCat.restrictScalars ρ).obj N)
    { toFun := fun (x : N) => (q • x : N)
      map_add' := fun (x y : N) => smul_add q x y
      map_smul' := fun r (x : N) => show q • ρ r • x = ρ r • q • x by
        rw [smul_smul, smul_smul, (hq r).eq] }
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun x => (f.hom.map_smul q x).symm)

section Evaluation

variable {k S B : Type u} [CommRing k] [CommRing S] [CommRing B] [Algebra k S] [Algebra k B]
  [Algebra S B] [IsScalarTower k S B]
  {ρ : differentialOperators k S →ₐ[k] differentialOperators k B}
  (hρ : ∀ P, ρ P • transferUnit k S B = op P • transferUnit k S B)

variable (ρ) in
/-- A module over the operators of an algebra as a module over those of another one. -/
abbrev restrictAlong : ModuleCat.{u} (differentialOperators k B) ⥤
    ModuleCat.{u} (differentialOperators k S) :=
  ModuleCat.restrictScalars ρ.toRingHom

/-- The value at the structure map of maps out of the transfer module, if the operators of the
source act on it through the operators of the target. -/
def transferEvaluation : homFunctor (differentialOperators k B) (differentialOperators k S)
    (transferOperators k S B) ⟶ restrictAlong ρ where
  app N := ModuleCat.ofHom (X := (homFunctor (differentialOperators k B) (differentialOperators k S)
      (transferOperators k S B)).obj N) (Y := (restrictAlong ρ).obj N)
    { toFun := fun (φ : transferOperators k S B →ₗ[differentialOperators k B] N) =>
        φ (transferUnit k S B)
      map_add' := fun _ _ => rfl
      map_smul' := fun P (φ : transferOperators k S B →ₗ[differentialOperators k B] N) =>
        (congrArg φ (hρ P).symm).trans (φ.map_smul _ _) }

/-- A map out of the transfer module is known by its value, if the structure map generates it. -/
theorem injective_transferEvaluation
    (h : ∀ R : transferOperators k S B, ∃ P : differentialOperators k B, P • transferUnit k S B = R)
    (N : ModuleCat.{u} (differentialOperators k B)) :
    Function.Injective ((transferEvaluation hρ).app N) :=
  fun (φ ψ : transferOperators k S B →ₗ[differentialOperators k B] N)
    (h' : φ (transferUnit k S B) = ψ (transferUnit k S B)) => LinearMap.ext fun R => by
  obtain ⟨P, rfl⟩ := h R
  rw [map_smul, map_smul, h']

/-- If the transfer module is free on the structure map, the maps out of it are the values. -/
theorem isIso_transferEvaluation
    (h : Function.Bijective fun P : differentialOperators k B => P • transferUnit k S B) :
    IsIso (transferEvaluation hρ) := by
  have : ∀ N, IsIso ((transferEvaluation hρ).app N) := fun N => by
    refine (ConcreteCategory.isIso_iff_bijective _).2
      ⟨injective_transferEvaluation hρ h.2 N, fun (x : N) => ?_⟩
    exact exists_linearMap_eq_of_smul_eq_zero (D := differentialOperators k B) (d := 0)
      (T := transferOperators k S B) (e := transferUnit k S B) (fun R => h.2 R)
      (fun P hP => ⟨0, by rw [mul_zero]; exact h.1 (hP.trans (zero_smul _ _).symm)⟩)
      (zero_smul _ x)
  exact NatIso.isIso_of_isIso_app _

end Evaluation

namespace IsMonomialBasis

section Restriction

variable {M : Type*} {k S B : Type u} [CommRing k] [AddMonoid M] [CommRing S] [CommRing B]
  [Algebra k S] [Algebra k B] [Algebra S B] [IsScalarTower k S B] {b : Module.Basis M S B}
  (hb : IsMonomialBasis b)

variable (k) in
/-- A module over the operators of the polynomials as a module over those of the constants. -/
abbrev restrictOperators : ModuleCat.{u} (differentialOperators k B) ⥤
    ModuleCat.{u} (differentialOperators k S) :=
  restrictAlong (hb.operatorMap k)

variable (k) in
/-- The value at the structure map of maps out of the transfer module. -/
abbrev evaluation : homFunctor (differentialOperators k B) (differentialOperators k S)
    (transferOperators k S B) ⟶ hb.restrictOperators k :=
  transferEvaluation hb.operatorMap_smul_transferUnit

end Restriction

variable {k S B : Type u} [Field k] [CommRing S] [CommRing B] [Algebra k S] [Algebra k B]
  [Algebra S B] [IsScalarTower k S B] {b : Module.Basis ℕ S B} (hb : IsMonomialBasis b)
  {D : Derivation S B B} (hD : D (b 1) = 1)

variable (k) in
/-- The derivative along the variable acts on modules. -/
def derivativeMap : hb.restrictOperators k ⟶ hb.restrictOperators k :=
  scalarTransformation _ (relativeOperator k S B D) (hb.operatorMap_commute hD)

/-- It kills the values of maps out of the transfer module. -/
theorem evaluation_comp_derivativeMap : hb.evaluation k ≫ hb.derivativeMap k hD = 0 := by
  refine NatTrans.ext (funext fun N => ModuleCat.hom_ext (LinearMap.ext fun φ => ?_))
  exact (LinearMap.map_smul (show transferOperators k S B →ₗ[differentialOperators k B] N from φ)
    _ _).symm.trans ((congrArg _ (relativeOperator_smul_transferUnit D)).trans (map_zero _))

variable [CharZero k]

include hb hD in
/-- An element killed by the derivative is the value of a map out of the transfer module. -/
theorem exists_evaluation_eq {N : ModuleCat.{u} (differentialOperators k B)} {x : N}
    (hx : relativeOperator k S B D • x = 0) :
    ∃ φ : transferOperators k S B →ₗ[differentialOperators k B] N, φ (transferUnit k S B) = x :=
  exists_linearMap_eq_of_smul_eq_zero (D := differentialOperators k B)
    (d := relativeOperator k S B D) (T := transferOperators k S B) (e := transferUnit k S B)
    hb.exists_smul_transferUnit (fun _ hP => hb.exists_eq_mul hD hP) hx

include hb hD in
/-- The derivative along the variable is surjective on injective modules. -/
theorem exists_relativeOperator_smul_eq (N : ModuleCat.{u} (differentialOperators k B))
    [Injective N] (x : N) : ∃ y : N, relativeOperator k S B D • y = x :=
  exists_smul_eq_of_injective (D := differentialOperators k B) (d := relativeOperator k S B D)
    (fun _ hP => hb.eq_zero_of_mul_relativeOperator hD hP) N x

/-- **On an injective module the derivative is surjective with kernel the maps out of the transfer
module.** -/
theorem shortExact_evaluation (N : ModuleCat.{u} (differentialOperators k B)) [Injective N] :
    (ShortComplex.mk ((hb.evaluation k).app N) ((hb.derivativeMap k hD).app N)
      (NatTrans.congr_app (hb.evaluation_comp_derivativeMap hD) N)).ShortExact where
  exact := (ShortComplex.moduleCat_exact_iff _).2 fun _ hx => hb.exists_evaluation_eq hD hx
  mono_f := (ModuleCat.mono_iff_injective _).2
    (injective_transferEvaluation hb.operatorMap_smul_transferUnit hb.exists_smul_transferUnit N)
  epi_g := (ModuleCat.epi_iff_surjective _).2 (hb.exists_relativeOperator_smul_eq hD N)

end IsMonomialBasis

end DerivedGeometry

end
