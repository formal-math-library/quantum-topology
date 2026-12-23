import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImage
import Canon.Lemmas.MainEquivalence.Coefficients.ExponentialTwist
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Inverse images of twisted modules

A module over the operators of `R` may be twisted by the exponential of a function `ψ`. Its inverse
image along `R → S` is that of the module, twisted by the exponential of the image of `ψ`.

## Main definitions

* `DerivedGeometry.SmoothCrystals.twist`: the twist.
* `DerivedGeometry.SmoothCrystals.twistInverseImage`: inverse images of twisted modules.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct
open Module.End (locExp truncExp)

/-- The exponential on a vector is a truncated exponential after any linear map that intertwines
the endomorphism with another one. -/
theorem Module.End.exists_map_locExp {k V W : Type*} [Field k] [CharZero k] [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] {D : Module.End k V} {D' : Module.End k W}
    (hD : ∀ v, ∃ n, (D ^ n) v = 0) {f : V →ₗ[k] W} (h : ∀ v, f (D v) = D' (f v)) (v : V) :
    ∃ N, ∀ I, N ≤ I → f (locExp D hD v) = truncExp D' I (f v) := by
  obtain ⟨N, hN⟩ := hD v
  refine ⟨N, fun I hI => ?_⟩
  have hpow (n : ℕ) : f ((D ^ n) v) = (D' ^ n) (f v) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, h, ih]
  rw [Module.End.locExp_apply_eq_truncExp hD hN hI, Module.End.truncExp_apply,
    Module.End.truncExp_apply, map_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [map_smul, hpow]

/-- A semilinear isomorphism as an isomorphism with the restriction of scalars. -/
def ModuleCat.isoRestrictScalars {R S : Type u} [Ring R] [Ring S] (f : R →+* S)
    {M : ModuleCat.{u} R} {N : ModuleCat.{u} S} (g : M ≃+ N)
    (h : ∀ (r : R) (x : M), g (r • x) = f r • g x) : M ≅ (ModuleCat.restrictScalars f).obj N :=
  let φ : M →ₛₗ[f] N := { g with map_smul' := h }
  have : IsIso (ModuleCat.semilinearMapAddEquiv f M N φ) :=
    (ConcreteCategory.isIso_iff_bijective _).2 g.bijective
  asIso (ModuleCat.semilinearMapAddEquiv f M N φ)

theorem ModuleCat.isoRestrictScalars_naturality {R S : Type u} [Ring R] [Ring S] (f : R →+* S)
    {M M' : ModuleCat.{u} R} {N N' : ModuleCat.{u} S} {g : M ≃+ N} {g' : M' ≃+ N'}
    (h : ∀ (r : R) (x : M), g (r • x) = f r • g x)
    (h' : ∀ (r : R) (x : M'), g' (r • x) = f r • g' x) {a : M ⟶ M'} {b : N ⟶ N'}
    (hab : ∀ x, g' (a x) = b (g x)) :
    a ≫ (isoRestrictScalars f g' h').hom =
      (isoRestrictScalars f g h).hom ≫ (ModuleCat.restrictScalars f).map b :=
  ModuleCat.hom_ext (LinearMap.ext hab)

namespace DerivedGeometry.SmoothCrystals

attribute [local instance] functionsModule

variable {k R S : Type u} [Field k] [CharZero k] [CommRing R] [CommRing S] [Algebra k R]
  [Algebra k S] [Algebra R S] [IsScalarTower k R S]

/-- The twist of operators of finite order, linear over functions. -/
def twistOperators (ψ : R) : operators k R R →ₗ[R] operators k R R where
  toFun P := ⟨expTwist ψ (toDifferentialOperator k R P), (mem_operators k R R).2 (expTwist ψ _).2⟩
  map_add' P Q := Subtype.ext (by rw [map_add, map_add]; rfl)
  map_smul' r P := Subtype.ext (by
    rw [toDifferentialOperator_smul, map_mul, expTwist_mulOperator]
    rfl)

variable (k S) in
/-- The commutator of operators `R → S` with a function. -/
def commutatorAlong (ψ : R) : Module.End k (R →ₗ[k] S) :=
  LinearMap.lcomp k S (LinearMap.mulLeft k ψ) -
    LinearMap.llcomp k R S S (LinearMap.mulLeft k (algebraMap R S ψ))

/-- The twist of operators `R → S` is a truncated exponential. -/
theorem exists_contract_twistOperators (ψ : R) (z : S ⊗[R] operators k R R) :
    ∃ N, ∀ I, N ≤ I → contract k R S (LinearMap.lTensor S (twistOperators ψ) z) =
      truncExp (commutatorAlong k S ψ) I (contract k R S z) := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, fun I _ => by simp only [map_zero]⟩
  | add z z' hz hz' =>
    obtain ⟨N, hN⟩ := hz
    obtain ⟨N', hN'⟩ := hz'
    exact ⟨max N N', fun I hI => by
      rw [map_add, map_add, map_add, map_add, hN I (le_of_max_le_left hI),
        hN' I (le_of_max_le_right hI)]⟩
  | tmul s Q =>
    let f : differentialOperators k R →ₗ[k] (R →ₗ[k] S) :=
      { toFun := fun P => ((LinearMap.toSpanSingleton R S s).restrictScalars k).comp P.1
        map_add' := fun P P' => LinearMap.ext fun r => add_smul _ _ s
        map_smul' := fun a P => LinearMap.ext fun r => smul_assoc a _ s }
    have hf (P : differentialOperators k R) :
        f (commutatorWith k (mulOperator (k := k) ψ) P) = commutatorAlong k S ψ (f P) :=
      LinearMap.ext fun r => by
        change (P.1 (ψ * r) - ψ * P.1 r) • s = P.1 (ψ * r) • s - algebraMap R S ψ * P.1 r • s
        rw [sub_smul, mul_smul, Algebra.smul_def ψ]
    obtain ⟨N, hN⟩ := Module.End.exists_map_locExp (V := differentialOperators k R) (f := f)
      (D := commutatorWith k (mulOperator (k := k) ψ)) (D' := commutatorAlong k S ψ)
      (exists_commutatorWith_pow_eq_zero ψ) hf (toDifferentialOperator k R Q)
    have h (Q : operators k R R) : contract k R S (s ⊗ₜ[R] Q) = f (toDifferentialOperator k R Q) :=
      rfl
    refine ⟨N, fun I hI => ?_⟩
    rw [LinearMap.lTensor_tmul, h, h, ← hN I hI]
    rfl

variable [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)]

/-- The twist of operators `R → S` is compatible with that of the operators of `S`. -/
theorem twistOperators_postcompose (ψ : R) (P : differentialOperators k S) (s : S) :
    LinearMap.lTensor S (twistOperators ψ) (postcompose k R S P (s ⊗ₜ[R] oneOperator k R)) =
      postcompose k R S (expTwist (algebraMap R S ψ) P) (s ⊗ₜ[R] oneOperator k R) := by
  obtain ⟨N, hN⟩ := exists_contract_twistOperators ψ (postcompose k R S P (s ⊗ₜ[R] oneOperator k R))
  let x : R →ₗ[k] S := (LinearMap.toSpanSingleton R S s).restrictScalars k
  let f : differentialOperators k S →ₗ[k] (R →ₗ[k] S) :=
    { toFun := fun P => P.1.comp x
      map_add' := fun P P' => rfl
      map_smul' := fun a P => rfl }
  have hf (P : differentialOperators k S) :
      f (commutatorWith k (mulOperator (k := k) (algebraMap R S ψ)) P) =
        commutatorAlong k S ψ (f P) :=
    LinearMap.ext fun r => by
      change P.1 (algebraMap R S ψ * r • s) - algebraMap R S ψ * P.1 (r • s) =
        P.1 ((ψ * r) • s) - algebraMap R S ψ * P.1 (r • s)
      rw [mul_smul, Algebra.smul_def ψ]
  obtain ⟨N', hN'⟩ := Module.End.exists_map_locExp (V := differentialOperators k S) (f := f)
    (D := commutatorWith k (mulOperator (k := k) (algebraMap R S ψ))) (D' := commutatorAlong k S ψ)
    (exists_commutatorWith_pow_eq_zero _) hf P
  refine transfer_ext fun r => ?_
  have h : contract k R S (postcompose k R S P (s ⊗ₜ[R] oneOperator k R)) = f P :=
    LinearMap.ext fun r => contract_postcompose k R S P _ r
  rw [hN _ (le_max_left N N'), h, ← hN' _ (le_max_right N N'), contract_postcompose]
  rfl

/-- Modules twisted by the exponential of a function `ψ`. -/
abbrev twist (ψ : R) :
    ModuleCat.{u} (differentialOperators k R) ⥤ ModuleCat.{u} (differentialOperators k R) :=
  ModuleCat.restrictScalars (expTwist (k := k) ψ).toRingEquiv.toRingHom

omit [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)] in
/-- Elements of a module that is isomorphic to a twisted one. -/
theorem exists_forall_smul_eq_zero_iff {ψ : R} {M N : ModuleCat.{u} (differentialOperators k R)}
    (e : M ≅ (twist ψ).obj N) (v : M) :
    ∃ y : N, ∀ P : differentialOperators k R, P • v = 0 ↔ expTwist ψ P • y = 0 :=
  ⟨e.hom.hom v, fun P => e.toLinearEquiv.map_eq_zero_iff.symm.trans
    (Iff.of_eq (congrArg (· = 0) (e.toLinearEquiv.map_smul P v)))⟩

/-- A twisted module is the module itself over functions. -/
def twistFunctions (ψ : R) (M : ModuleCat.{u} (differentialOperators k R)) :
    (twist ψ).obj M ≃ₗ[R] M where
  toFun m := m
  map_add' _ _ := rfl
  map_smul' r m := congrArg (fun P : differentialOperators k R => P • (show M from m))
    (expTwist_mulOperator ψ r)
  invFun m := m
  left_inv _ := rfl
  right_inv _ := rfl

/-- The comparison of tensor products commutes with the action of operators. -/
theorem twistFunctions_inducedAction (ψ : R) (M : ModuleCat.{u} (differentialOperators k R))
    (P : differentialOperators k S) (x : S ⊗[R] (twist ψ).obj M) :
    (twistFunctions ψ M).toLinearMap.lTensor S (inducedAction _ (mulOperator_smul _) P x) =
      inducedAction M (mulOperator_smul M) (expTwist (algebraMap R S ψ) P)
        ((twistFunctions ψ M).toLinearMap.lTensor S x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s m =>
    rw [inducedAction_tmul, LinearMap.lTensor_tmul, inducedAction_tmul,
      ← twistOperators_postcompose, ← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply]
    rfl

/-- The comparison of the inverse image of a twisted module with the inverse image. -/
def twistTensor (ψ : R) (M : ModuleCat.{u} (differentialOperators k R)) :
    inverseImageObj S ((twist ψ).obj M) ≃+ inverseImageObj S M :=
  ((twistFunctions ψ M).lTensor S).toAddEquiv

theorem twistTensor_smul (ψ : R) (M : ModuleCat.{u} (differentialOperators k R))
    (P : differentialOperators k S) (x : inverseImageObj S ((twist ψ).obj M)) :
    twistTensor ψ M (P • x) = expTwist (algebraMap R S ψ) P • twistTensor ψ M x :=
  twistFunctions_inducedAction ψ M P (toTensor _ x)

theorem twistTensor_naturality (ψ : R) {M N : ModuleCat.{u} (differentialOperators k R)}
    (u : M ⟶ N) (x : inverseImageObj S ((twist ψ).obj M)) :
    twistTensor ψ N (inverseImageMap ((twist ψ).map u) x) =
      inverseImageMap u (twistTensor ψ M x) := by
  have h (x : S ⊗[R] (twist ψ).obj M) :
      (twistFunctions ψ N).toLinearMap.lTensor S
        (LinearMap.lTensor S (functionsMap ((twist ψ).map u)) x) =
      LinearMap.lTensor S (functionsMap u) ((twistFunctions ψ M).toLinearMap.lTensor S x) := by
    rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply]
    rfl
  exact h x

/-- **The inverse image of a twisted module** is the twisted inverse image. -/
def twistInverseImage (ψ : R) : twist ψ ⋙ inverseImage k R S ≅
    inverseImage k R S ⋙ twist (algebraMap R S ψ) :=
  NatIso.ofComponents (fun M => ModuleCat.isoRestrictScalars _ (twistTensor (S := S) ψ M)
    (twistTensor_smul ψ M)) fun u => ModuleCat.isoRestrictScalars_naturality _ _ _
      (twistTensor_naturality ψ u)

end DerivedGeometry.SmoothCrystals

end
