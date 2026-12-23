import Canon.Lemmas.LanglandsStatement.Whittaker.ShriekTransfer
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Differential operators on the coefficients of polynomials

Let an `S`-algebra `B` have a basis of monomials, for instance let `B` be a ring of polynomials over
`S`. Operators from `S` to `B` extend to operators of `B` that commute with the monomials. So the
operators of `S` act on coefficients.

## Main definitions and results

* `DerivedGeometry.IsMonomialBasis`: a basis whose elements multiply like those of a monoid.
* `DerivedGeometry.IsMonomialBasis.extend`: the extension of an operator.
* `DerivedGeometry.IsMonomialBasis.operatorMap`: the operators of `S` act on coefficients.
-/

universe u

noncomputable section

namespace DerivedGeometry

/-- A basis of monomials: its elements multiply like those of a monoid. -/
structure IsMonomialBasis {M S B : Type*} [AddMonoid M] [CommRing S] [CommRing B] [Algebra S B]
    (b : Module.Basis M S B) : Prop where
  zero_eq_one : b 0 = 1
  add_eq_mul (m n : M) : b (m + n) = b m * b n

/-- The powers of a variable are a basis of monomials. -/
theorem isMonomialBasis_polynomial (S : Type*) [CommRing S] :
    IsMonomialBasis (Polynomial.basisMonomials S) where
  zero_eq_one := by simp
  add_eq_mul m n := by simp [Polynomial.monomial_mul_monomial]

/-- The monomials in several variables are a basis of monomials. -/
theorem isMonomialBasis_mvPolynomial (σ S : Type*) [CommRing S] :
    IsMonomialBasis (MvPolynomial.basisMonomials σ S) where
  zero_eq_one := by simp
  add_eq_mul m n := by simp [MvPolynomial.monomial_mul]

/-- An additive property of the multiples of a basis holds for all elements. -/
theorem induction_on_basis {M S B : Type*} [Semiring S] [AddCommMonoid B] [Module S B]
    (b : Module.Basis M S B) (p : B → Prop) (x : B) (h₀ : p 0) (h : ∀ (s : S) (m : M), p (s • b m))
    (hadd : ∀ x y, p x → p y → p (x + y)) : p x := by
  rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply]
  exact Finset.sum_induction _ p hadd h₀ fun m _ => h _ m

/-- Maps that are linear over a smaller ring agree if they agree on the multiples of a basis. -/
theorem hom_ext_basis {k M S B N : Type*} [Semiring k] [Semiring S] [AddCommMonoid B] [Module k B]
    [Module S B] [AddCommMonoid N] [Module k N] (b : Module.Basis M S B) {f g : B →ₗ[k] N}
    (h : ∀ (s : S) (m : M), f (s • b m) = g (s • b m)) : f = g :=
  LinearMap.ext fun x => induction_on_basis b (fun x => f x = g x) x (by simp) h
    fun x y hx hy => by rw [map_add, map_add, hx, hy]

namespace IsMonomialBasis

section Extension

variable {k M S B : Type*} [CommRing k] [AddMonoid M] [CommRing S] [CommRing B] [Algebra k S]
  [Algebra k B] [Algebra S B] [IsScalarTower k S B] {b : Module.Basis M S B}

variable (b) in
/-- **The extension of an operator** from the constants to all polynomials that commutes with the
monomials. -/
def extend (R : S →ₗ[k] B) : B →ₗ[k] B :=
  (Finsupp.lsum k fun m => LinearMap.mulRight k (b m) ∘ₗ R) ∘ₗ
    b.repr.toLinearMap.restrictScalars k

omit [AddMonoid M] in
theorem extend_smul (R : S →ₗ[k] B) (s : S) (m : M) : extend b R (s • b m) = R s * b m := by
  have h : b.repr (s • b m) = Finsupp.single m s := by
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single_one]
  simp [extend, h]

variable (hb : IsMonomialBasis b)
include hb

theorem extend_algebraMap (R : S →ₗ[k] B) (s : S) : extend b R (algebraMap S B s) = R s := by
  rw [Algebra.algebraMap_eq_smul_one, ← hb.zero_eq_one, extend_smul, hb.zero_eq_one, mul_one]

/-- The commutator of an extension with a monomial. -/
theorem scalarCommutator_extend (R : S →ₗ[k] B) (s : S) (m : M) :
    scalarCommutator (extend b R) (s • b m) =
      Algebra.lsmul k k B (b m) ∘ₗ extend b (scalarCommutator R s) :=
  hom_ext_basis b fun s' n => by
    simp only [scalarCommutator_apply, LinearMap.comp_apply, extend_smul, Algebra.lsmul_coe,
      smul_eq_mul, smul_mul_smul_comm, ← hb.add_eq_mul]
    simp only [Algebra.smul_def, hb.add_eq_mul]
    ring

/-- An extension has the order of the operator. -/
theorem isDifferentialOperatorLE_extend {n : ℕ} {R : S →ₗ[k] B}
    (hR : IsDifferentialOperatorLE S n R) : IsDifferentialOperatorLE B n (extend b R) := by
  have h₀ (P : B →ₗ[k] B) : scalarCommutator P (0 : B) = 0 := LinearMap.ext fun b => by simp
  have hadd (P : B →ₗ[k] B) (x y : B) :
      scalarCommutator P (x + y) = scalarCommutator P x + scalarCommutator P y :=
    LinearMap.ext fun b => by
      simp only [scalarCommutator_apply, LinearMap.add_apply, add_smul, map_add]
      abel
  induction n generalizing R with
  | zero =>
    refine fun x y => sub_eq_zero.1 (LinearMap.congr_fun (induction_on_basis b (fun x =>
      scalarCommutator (extend b R) x = 0) x (h₀ _) (fun s m => ?_) fun x y hx hy => ?_) y)
    · have h : scalarCommutator R s = 0 := LinearMap.ext fun x => sub_eq_zero.2 (hR s x)
      rw [hb.scalarCommutator_extend, h]
      exact hom_ext_basis b fun s' j => by simp [extend_smul]
    · rw [hadd, hx, hy, add_zero]
  | succ n ih =>
    refine fun x => induction_on_basis b (fun x =>
      IsDifferentialOperatorLE B n (scalarCommutator (extend b R) x)) x ?_ (fun s m => ?_)
        fun x y hx hy => ?_
    · rw [h₀]
      exact .zero n
    · rw [hb.scalarCommutator_extend, ← zero_add n]
      exact (IsDifferentialOperatorLE.lsmul _).comp (ih (hR s))
    · rw [hadd]
      exact hx.add hy

end Extension

section Operators

variable {k M S B : Type*} [CommRing k] [AddMonoid M] [CommRing S] [CommRing B] [Algebra k S]
  [Algebra k B] [Algebra S B] [IsScalarTower k S B] {b : Module.Basis M S B}

variable (b) in
/-- An operator of the constants acts on coefficients. -/
def onCoefficients (P : Module.End k S) : Module.End k B :=
  extend b ((IsScalarTower.toAlgHom k S B).toLinearMap ∘ₗ P)

omit [AddMonoid M] in
theorem onCoefficients_smul (P : Module.End k S) (s : S) (m : M) :
    onCoefficients b P (s • b m) = P s • b m :=
  (extend_smul _ s m).trans (Algebra.smul_def _ _).symm

variable (hb : IsMonomialBasis b)

variable (k) in
/-- **The operators of the constants act on coefficients.** -/
def operatorMap : differentialOperators k S →ₐ[k] differentialOperators k B :=
  AlgHom.ofLinearMap
    { toFun := fun P => ⟨onCoefficients b P.1, P.2.imp fun n h =>
        hb.isDifferentialOperatorLE_extend (zero_add n ▸
          IsDifferentialOperatorLE.comp (fun a x => by simp [Algebra.smul_def]) h)⟩
      map_add' := fun P Q => Subtype.ext (hom_ext_basis b fun s i => by
        simp only [AddMemClass.coe_add, LinearMap.add_apply, onCoefficients_smul, add_smul])
      map_smul' := fun c P => Subtype.ext (hom_ext_basis b fun s i => by
        simp only [SetLike.val_smul, LinearMap.smul_apply, onCoefficients_smul, smul_assoc,
          RingHom.id_apply]) }
    (Subtype.ext (hom_ext_basis b fun s i => onCoefficients_smul _ s i))
    fun P Q => Subtype.ext (hom_ext_basis b fun s i => by
      refine (onCoefficients_smul _ s i).trans (Eq.symm ?_)
      show onCoefficients b P.1 (onCoefficients b Q.1 (s • b i)) = _
      rw [onCoefficients_smul, onCoefficients_smul]
      rfl)

theorem operatorMap_smul (P : differentialOperators k S) (s : S) (m : M) :
    (hb.operatorMap k P : Module.End k B) (s • b m) = (P : Module.End k S) s • b m :=
  onCoefficients_smul _ s m

/-- Functions on the base act as functions. -/
theorem operatorMap_mulOperator (s : S) :
    hb.operatorMap k (mulOperator s) = mulOperator (algebraMap S B s) :=
  Subtype.ext (hom_ext_basis b fun s' i => (hb.operatorMap_smul _ s' i).trans (by
    rw [mulOperator_apply, mulOperator_apply, ← Algebra.smul_def, mul_smul]))

end Operators

section Transfer

variable {M : Type*} {k S B : Type u} [CommRing k] [AddMonoid M] [CommRing S] [CommRing B]
  [Algebra k S] [Algebra k B] [Algebra S B] [IsScalarTower k S B] {b : Module.Basis M S B}
  (hb : IsMonomialBasis b)

include hb in
/-- Operators from the constants extend. -/
theorem exists_smul_transferUnit (R : transferOperators k S B) :
    ∃ P : differentialOperators k B, P • transferUnit k S B = R :=
  ⟨⟨extend b R.1, R.2.imp fun _ h => hb.isDifferentialOperatorLE_extend h⟩,
    Subtype.ext (LinearMap.ext fun s => hb.extend_algebraMap R.1 s)⟩

include hb in
/-- Without variables all operators come from the constants. -/
theorem bijective_smul_transferUnit [Subsingleton M] :
    Function.Bijective fun P : differentialOperators k B => P • transferUnit k S B := by
  refine ⟨fun P Q h => Subtype.ext (hom_ext_basis b fun s m => ?_), hb.exists_smul_transferUnit⟩
  rw [Subsingleton.elim m 0, hb.zero_eq_one, ← Algebra.algebraMap_eq_smul_one]
  exact LinearMap.congr_fun (congrArg Subtype.val h) s

/-- On the transfer module the operators of the constants act before. -/
theorem operatorMap_smul_transferUnit (P : differentialOperators k S) :
    hb.operatorMap k P • transferUnit k S B = MulOpposite.op P • transferUnit k S B :=
  Subtype.ext (LinearMap.ext fun s => hb.extend_algebraMap _ s)

end Transfer

end IsMonomialBasis

end DerivedGeometry

end
