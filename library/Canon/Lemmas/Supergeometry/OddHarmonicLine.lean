import Canon.Lemmas.Supergeometry.OddHarmonicSpinors
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The lines of the twists of dimension `0|1` and harmonic spinors

The lines of the twists on closed Euclidean manifolds of dimension `0|1` are built from the harmonic
spinors: that of `T^1` is their top exterior power, that of `T^{-1}` is its dual, and those of the
other twists are the tensor powers of these two.

## Main definitions

* `Supermanifold.OddFamily.TwistSection.timesMap`: the product of sections of `T^m` and `T^n`.
* `Supermanifold.OddFamily.HarmonicSpinor.toDual`: the pairing of the sections of `T^{-1}` with the
  exterior products of harmonic spinors.

## Main results

* `Supermanifold.OddFamily.HarmonicSpinor.exists_basis_and_bijective`: near each point of the
  parameters the harmonic spinors have a finite basis, and the lines of `T^1` and `T^{-1}` are their
  top exterior power and its dual.
* `Supermanifold.OddFamily.TwistSection.bijective_lift_timesMap`: `T^{m+n}` is the tensor product of
  `T^m` and `T^n`.
-/

open TopologicalSpace
open scoped TensorProduct

noncomputable section

universe u

namespace Supermanifold.OddFamily

variable {S T : Supermanifold.{u}} {Y : OddFamily S} {U : Opens S.space} {k : ℕ} {m n : ℤ}

namespace TwistSection

/-- The product of sections of `T^m` and `T^n`, with the products of their coefficients. -/
def times (s : Y.TwistSection m U) (t : Y.TwistSection n U) : Y.TwistSection (m + n) U where
  coeff φ h := s.coeff φ h * t.coeff φ h
  coeff_change φ φ' f σ e hb he h h' := by
    rw [s.coeff_change φ φ' f σ e hb he h h', t.coeff_change φ φ' f σ e hb he h h',
      multiplier_add, (commute_multiplier n σ e _).symm.mul_mul_mul_comm]
    exact congrArg _ (map_mul f.onGlobal.toAlgHom _ _).symm

variable (Y U m n) in
/-- The product of sections of `T^m` and `T^n` is bilinear over the even functions. -/
def timesMap : Y.TwistSection m U →ₗ[(S.functions U).evenSubalgebra] Y.TwistSection n U
    →ₗ[(S.functions U).evenSubalgebra] Y.TwistSection (m + n) U :=
  LinearMap.mk₂ _ times (fun _ _ _ => ext fun _ _ => add_mul _ _ _)
    (fun _ _ _ => ext fun _ _ => mul_assoc _ _ _) (fun _ _ _ => ext fun _ _ => mul_add _ _ _)
    fun r s t => ext fun {T _} φ h => by
      have hr : φ.base.pullTo h r.1 * s.coeff φ h = s.coeff φ h * φ.base.pullTo h r.1 :=
        (T.functions ⊤).even_comm _ _ ((φ.base.pullTo h).onEven r).2
      refine (mul_assoc _ _ _).symm.trans ((congrArg (· * _) hr.symm).trans (mul_assoc _ _ _))

variable (hS : S.oddDim = 0) (φ : Y.Frame (S.sub U) k) (hφ : φ.base = S.incl U)

include hS φ hφ in
theorem exists_basis (n : ℤ) : ∃ B : Module.Basis Unit (S.functions U).evenSubalgebra
    (Y.TwistSection n U), (B ()).coeff φ (HarmonicSpinor.isOver_of_eq hφ) = 1 := by
  have h := HarmonicSpinor.isOver_of_eq hφ
  obtain ⟨s, hs⟩ := (bijective_coeff_sub n φ hφ h).2 1
  have hb := HarmonicSpinor.bijective_of_basis φ hφ h hS
    (Module.Basis.singleton Unit (S.functions U).evenSubalgebra)
    (LinearMap.toSpanSingleton (S.functions U).evenSubalgebra (Y.TwistSection n U) s) (by
      rw [Module.Basis.singleton_apply, LinearMap.toSpanSingleton_apply, one_smul]
      exact hs)
  refine ⟨(Module.Basis.singleton Unit (S.functions U).evenSubalgebra).map
    (LinearEquiv.ofBijective _ hb), ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.singleton_apply, LinearEquiv.ofBijective_apply,
    LinearMap.toSpanSingleton_apply, one_smul]
  exact hs

include hS hφ in
/-- The twist `T^{m+n}` is the tensor product of `T^m` and `T^n`. -/
theorem bijective_lift_timesMap (m n : ℤ) :
    Function.Bijective (TensorProduct.lift (timesMap Y U m n)) := by
  have h := HarmonicSpinor.isOver_of_eq hφ
  obtain ⟨B, hB⟩ := exists_basis hS φ hφ m
  obtain ⟨C, hC⟩ := exists_basis hS φ hφ n
  refine HarmonicSpinor.bijective_of_basis φ hφ h hS
    ((B.tensorProduct C).reindex (Equiv.prodPUnit Unit)) _ ?_
  rw [Module.Basis.reindex_apply, Module.Basis.tensorProduct_apply]
  exact (congrArg₂ (· * ·) hB hC).trans (one_mul 1)

variable (Y U) in
/-- The functions on `U` as sections of an even power of the twist. -/
def ofFunctionMap (hn : Even n) :
    (S.functions U).evenSubalgebra →ₗ[(S.functions U).evenSubalgebra] Y.TwistSection n U where
  toFun a := ofFunction hn Y a.1
  map_add' a b := ext fun φ h => map_add (φ.base.pullTo h).toAlgHom a.1 b.1
  map_smul' a b := ext fun φ h => map_mul (φ.base.pullTo h).toAlgHom a.1 b.1

end TwistSection

namespace HarmonicSpinor

variable (hS : S.oddDim = 0) (hY : IsProperMap Y.proj.toContinuousMap)

include hS hY in
theorem bijective_ofFunctionMap (hn : Even n) :
    Function.Bijective (TwistSection.ofFunctionMap Y U hn) :=
  (TwistSection.bijective_ofFunction hn hY).comp
    (bijective_val_even hS)

variable (Y U k) in
/-- The pairing of the sections of `T^{-1}` with the exterior products of `k` harmonic spinors. -/
def toDual : Y.TwistSection (-1) U →ₗ[(S.functions U).evenSubalgebra]
    Module.Dual (S.functions U).evenSubalgebra
      (⋀[(S.functions U).evenSubalgebra]^k (Y.HarmonicSpinor U)) :=
  ((TwistSection.timesMap Y U (-1) 1).compl₁₂ .id (ofExterior Y U k)).compr₂
    (LinearEquiv.ofBijective _ (bijective_ofFunctionMap hS hY (by decide))).symm.toLinearMap

theorem pullTo_toDual (s : Y.TwistSection (-1) U)
    (w : ⋀[(S.functions U).evenSubalgebra]^k (Y.HarmonicSpinor U)) {k' : ℕ} (φ : Y.Frame T k')
    (h : φ.IsOver U) : φ.base.pullTo h (toDual Y U k hS hY s w).1 =
      s.coeff φ h * (ofExterior Y U k w).coeff φ h :=
  congrArg (fun s : Y.TwistSection (-1 + 1) U => s.coeff φ h)
    ((LinearEquiv.ofBijective _ (bijective_ofFunctionMap hS hY (by decide))).apply_symm_apply _)

/-- The line of the twist `T^{-1}` on a family of closed Euclidean manifolds of dimension `0|1` is
the dual of the top exterior power of the harmonic spinors. -/
theorem bijective_toDual (φ : Y.Frame (S.sub U) k) (hφ : φ.base = S.incl U) :
    Function.Bijective (toDual Y U k hS hY) := by
  have h := isOver_of_eq hφ
  obtain ⟨B, hB⟩ := exists_basis_exteriorPower φ hφ h hS
  have hb : Function.Bijective fun l : Module.Dual (S.functions U).evenSubalgebra
      (⋀[(S.functions U).evenSubalgebra]^k (Y.HarmonicSpinor U)) =>
        φ.base.pullTo h (l (B ())).1 :=
    (bijective_pullTo_base φ hφ h).comp ((bijective_val_even hS).comp
      ((Equiv.funUnique Unit _).bijective.comp
        (B.constr (S.functions U).evenSubalgebra).symm.bijective))
  refine (hb.of_comp_iff' _).1 ?_
  convert TwistSection.bijective_coeff_sub (-1) φ hφ h using 2 with s
  exact (pullTo_toDual hS hY s (B ()) φ h).trans ((congrArg _ hB).trans (mul_one _))

include hY in
/-- Near each point of the parameters the harmonic spinors of a closed family have a finite basis,
and the lines of `T^1` and `T^{-1}` are their top exterior power and its dual. -/
theorem exists_basis_and_bijective (s : S.space) : ∃ (V : Opens S.space) (k : ℕ), s ∈ V ∧
    Nonempty (Module.Basis (Fin k) (S.functions V).evenSubalgebra (Y.HarmonicSpinor V)) ∧
      Function.Bijective (ofExterior Y V k) ∧ Function.Bijective (toDual Y V k hS hY) := by
  obtain ⟨V, k, φ, hs, hφ⟩ := exists_frame hY s
  exact ⟨V, k, hs, ⟨basis φ hφ (isOver_of_eq hφ) hS⟩, bijective_ofExterior hS φ hφ,
    bijective_toDual hS hY φ hφ⟩

end HarmonicSpinor

end Supermanifold.OddFamily

end
