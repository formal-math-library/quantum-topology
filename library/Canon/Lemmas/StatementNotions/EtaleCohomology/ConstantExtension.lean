/-
Extension of the constants of the line and of the punctured line to normal domains.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.GenericFibre

/-!
# Extension of constants

Let `k` be an algebraically closed field. The cohomology of roots of unity of the line and of the
punctured line over `k` does not change if the constants are extended to an algebraically closed
field or to an integrally closed domain with algebraically closed field of fractions.
-/

universe u v

open Polynomial TensorProduct nonZeroDivisors

namespace StatementNotions.EtaleCohomology

section Algebra

variable (k : Type u) [CommRing k] (V B : Type u) [CommRing V] [Algebra k V] [CommRing B]
  [Algebra k B] [Algebra k[X] B] [IsScalarTower k k[X] B]

attribute [local instance] Polynomial.algebra

/-- The extension of the constants of an algebra over the line is an algebra over the extended
line. -/
private lemma exists_algebra_polynomial : ∃ (_ : Algebra V[X] (V ⊗[k] B))
    (e : V[X] ⊗[k[X]] B ≃ₐ[V[X]] V ⊗[k] B), IsScalarTower V V[X] (V ⊗[k] B) ∧
      ∀ b, e (1 ⊗ₜ b) = 1 ⊗ₜ b := by
  let e := Algebra.IsPushout.cancelBaseChangeAlg k V k[X] V[X] B
  let : Algebra V[X] (V ⊗[k] B) :=
    (e.toRingHom.comp (algebraMap V[X] (V[X] ⊗[k[X]] B))).toAlgebra
  exact ⟨inferInstance, { e with commutes' := fun _ => rfl },
    .of_algebraMap_eq fun v => (e.commutes v).symm,
    Algebra.IsPushout.cancelBaseChangeAlg_tmul k V k[X] V[X] B⟩

end Algebra

namespace UnitsResolution

open Algebra.TensorProduct

variable {k : Type u} [Field k] [IsAlgClosed k] (J : UnitsResolution.{u, v} k) {N : ℕ}
  (hN : (N : k) ≠ 0)

section Field

variable (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]

include hN

/-- Extension of the constants of the line to an algebraically closed field. -/
theorem isTorsionEquiv_includeRight_polynomial :
    J.IsTorsionEquiv N (includeRight : k[X] →ₐ[k] K ⊗[k] k[X]) := by
  let e := polyEquivTensor k K
  have := (FlasqueComplex.isTorsionEquiv_algEquiv e).comp
    (J.isTorsionEquiv_polynomial hN ((e.symm : K ⊗[k] k[X] →ₐ[k] K[X]).comp includeRight))
  rwa [← AlgHom.comp_assoc, AlgEquiv.comp_symm] at this

attribute [local instance] Polynomial.algebra in
/-- Extension of the constants of the punctured line to an algebraically closed field. -/
theorem isTorsionEquiv_includeRight_away (B : Type u) [CommRing B] [Algebra k B] [Algebra k[X] B]
    [IsScalarTower k k[X] B] [IsLocalization.Away (X : k[X]) B] :
    J.IsTorsionEquiv N (includeRight : B →ₐ[k] K ⊗[k] B) := by
  obtain ⟨_, e, _, he⟩ := exists_algebra_polynomial k K B
  have hX : algebraMap k[X] K[X] X = X := Polynomial.map_X _
  have : IsLocalization.Away (algebraMap k[X] K[X] X) (K[X] ⊗[k[X]] B) := inferInstance
  rw [hX] at this
  have : IsLocalization.Away (X : K[X]) (K ⊗[k] B) :=
    IsLocalization.isLocalization_of_algEquiv (.powers (X : K[X])) e
  have : IsScalarTower k K[X] (K ⊗[k] B) := .to₁₃₄ k K K[X] (K ⊗[k] B)
  refine J.isTorsionEquiv_away (K := K) hN (includeRight : B →ₐ[k] K ⊗[k] B) ?_
  rw [includeRight_apply, ← he, ← hX, ← e.commutes, Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_self_apply]
  exact congr_arg e (Algebra.TensorProduct.tmul_one_eq_one_tmul _).symm

end Field

section Domain

variable (V : Type u) [CommRing V] [IsDomain V] [IsIntegrallyClosed V]
  [IsAlgClosed (FractionRing V)] [Algebra k V] {B : Type u} [CommRing B] [Algebra k B]
  [Algebra k[X] B] [IsScalarTower k k[X] B] [Algebra.Etale k[X] B]

include hN in
/-- If the extension of the constants of a curve to the field of fractions of `V` is an equivalence,
then the extension to `V` is one. -/
theorem isTorsionEquiv_includeRight_of_isAlgClosed
    (h : J.IsTorsionEquiv N (includeRight : B →ₐ[k] FractionRing V ⊗[k] B)) :
    J.IsTorsionEquiv N (includeRight : B →ₐ[k] V ⊗[k] B) := by
  let K := FractionRing V
  obtain ⟨_, e, _, -⟩ := exists_algebra_polynomial k V B
  have : Algebra.Etale V[X] (V ⊗[k] B) := .of_equiv e
  have : IsScalarTower k V[X] (V ⊗[k] B) := .to₁₃₄ k V V[X] (V ⊗[k] B)
  let φ : V ⊗[k] B →ₐ[k] K ⊗[k] B :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k V K) (AlgHom.id k B)
  have hφ (b : B) : φ (1 ⊗ₜ b) = 1 ⊗ₜ b := congr_arg (· ⊗ₜ[k] b) (map_one (algebraMap V K))
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower V (V ⊗[k] B) (K ⊗[k] B) := .of_algebraMap_eq fun v => rfl
  have : IsScalarTower k (V ⊗[k] B) (K ⊗[k] B) := .of_algebraMap_eq fun v => (φ.commutes v).symm
  have : IsLocalization (Algebra.algebraMapSubmonoid (V ⊗[k] B) V⁰) (K ⊗[k] B) :=
    IsLocalization.tensorProduct_tensorProduct k B V⁰ K (RingHom.ext hφ)
  refine (J.isTorsionEquiv_of_etale_polynomial (V := V) (V ⊗[k] B) (K ⊗[k] B) k
    (fun h => hN (by rw [h, Nat.cast_zero])) (by simpa using hN.isUnit.map (algebraMap k V))
    ).of_comp_left ?_
  rwa [show (IsScalarTower.toAlgHom k (V ⊗[k] B) (K ⊗[k] B)).comp includeRight = includeRight from
    AlgHom.ext hφ]

end Domain

end UnitsResolution

end StatementNotions.EtaleCohomology
