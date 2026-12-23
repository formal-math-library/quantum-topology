/-
Operators on a product that are linear over the functions on the first factor.
-/
import Canon.Lemmas.DerivedGeometry.OperatorTensor
import Canon.Lemmas.MainEquivalence.Covectors.ModuleRules
import Canon.Lemmas.MainEquivalence.Irregular.ActionFields

/-!
# Operators on a product over the first factor

A module over the operators on a product `G × U` of affine schemes on which an algebra `A` acts is a
module over the functions on `G` and over the operators on `U` with coefficients in `A`. Coordinates
on `U` give a differential frame, over which combinations of the coordinate fields have order one.
The operators on `U` with coefficients are the image of a ring `E` with a frame.

## Main definitions

* `DerivedGeometry.productOperator`: the homomorphism of rings of operators.
* `DerivedGeometry.productModule`: the module.

## Main results

* `DerivedGeometry.exists_productOperator_nf_eq`: combinations of the coordinate fields.
* `DerivedGeometry.toOperator_smul_productModule`: fields on the first factor.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct MvPolynomial

section Coefficients

variable {k H D E : Type*} [CommRing k] [CommRing H] [Algebra k H] [Semiring D] [Algebra k D]
  [Semiring E] [Algebra k E] (A : Type*) [CommRing A] [Algebra k A] (f : H ⊗[k] D →ₐ[k] E)

/-- A homomorphism with coefficients in the second factor of its source. -/
def AlgHom.tensorCoefficients : H ⊗[k] (A ⊗[k] D) →ₐ[k] A ⊗[k] E :=
  (Algebra.TensorProduct.map (AlgHom.id k A) f).comp
    (Algebra.TensorProduct.leftComm k H A D).toAlgHom

variable {A f}

/-- Commutators with an element that acts as a derivation on the first factor. -/
theorem AlgHom.one_tmul_mul_tensorCoefficients {v : H → H} {e : E}
    (he : ∀ h d, e * f (h ⊗ₜ d) = f (v h ⊗ₜ d) + f (h ⊗ₜ d) * e) (h : H) (d : A ⊗[k] D) :
    1 ⊗ₜ e * f.tensorCoefficients A (h ⊗ₜ d) =
      f.tensorCoefficients A (v h ⊗ₜ d) + f.tensorCoefficients A (h ⊗ₜ d) * 1 ⊗ₜ e := by
  induction d using TensorProduct.induction_on with
  | zero => simp only [tmul_zero, map_zero, mul_zero, zero_mul, add_zero]
  | add c d hc hd => rw [tmul_add, map_add, mul_add, hc, hd, tmul_add, map_add, add_mul,
      add_add_add_comm]
  | tmul a d =>
    have h1 (h : H) : f.tensorCoefficients A (h ⊗ₜ (a ⊗ₜ d)) = a ⊗ₜ f (h ⊗ₜ d) := rfl
    rw [h1, h1, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one, ← tmul_add, he]

end Coefficients

/-- A commutator relation on a module through a homomorphism. -/
theorem Module.smul_smul_of_mul_eq {D M : Type*} [Ring D] [AddCommGroup M] [Module D M]
    {e a b : D} (h : e * a = b + a * e) (x : M) : e • a • x = b • x + a • e • x := by
  rw [smul_smul, smul_smul, h, add_smul]

namespace DerivedGeometry

section Ring

variable (k H B : Type*) [Field k] [CommRing H] [Algebra k H] [CommRing B] [Algebra k B]

/-- The operators on a product that are linear over the functions on the first factor. -/
def firstLinearOperator :
    H ⊗[k] differentialOperators k B →ₐ[k] differentialOperators k (H ⊗[k] B) :=
  (tensorOperator k H B).comp (Algebra.TensorProduct.map mulOperator (AlgHom.id k _))

variable {k H B}

/-- The commutator with a field on the first factor. -/
theorem toOperator_mul_firstLinearOperator (v : Derivation k H H) (h : H)
    (P : differentialOperators k B) :
    (v.onFirstFactor (B := B)).toOperator * firstLinearOperator k H B (h ⊗ₜ P) =
      firstLinearOperator k H B (v h ⊗ₜ P) +
        firstLinearOperator k H B (h ⊗ₜ P) * (v.onFirstFactor (B := B)).toOperator := by
  refine Subtype.ext (TensorProduct.ext' fun a b => ?_)
  change v (h * a) ⊗ₜ[k] (P : Module.End k B) b = (v h * a) ⊗ₜ[k] (P : Module.End k B) b +
    (h * v a) ⊗ₜ[k] (P : Module.End k B) b
  rw [v.leibniz, TensorProduct.add_tmul, smul_eq_mul, smul_eq_mul, mul_comm a, add_comm]

variable {A E : Type*} [CommRing A] [Algebra k A] [Ring E] [Algebra k E] (H)
  (f : E →ₐ[k] A ⊗[k] differentialOperators k B)

/-- The operators on a product that are linear over the functions on the first factor, with
coefficients. -/
def productOperator : H ⊗[k] E →ₐ[k] A ⊗[k] differentialOperators k (H ⊗[k] B) :=
  ((firstLinearOperator k H B).tensorCoefficients A).comp
    (Algebra.TensorProduct.map (AlgHom.id k H) f)

variable {f} {H}

theorem productOperator_tmul {e : E} {a : A} {P : differentialOperators k B} (he : f e = a ⊗ₜ P)
    (h : H) : productOperator H f (h ⊗ₜ e) = a ⊗ₜ firstLinearOperator k H B (h ⊗ₜ P) :=
  congrArg (fun z => (firstLinearOperator k H B).tensorCoefficients A (h ⊗ₜ z)) he

variable (H) {C : Type*} [CommRing C] [Algebra k C] {n : ℕ} {Φ : DifferentialFrame C E n}
  (hΦ : ∀ a, Φ.coeff (algebraMap k C a) = algebraMap k E a) {i : B →ₐ[k] C}
  (hi : ∀ b, f (Φ.coeff (i b)) = 1 ⊗ₜ mulOperator b)

include hi

/-- Functions on the product as operators. -/
theorem productOperator_coeff (s : H ⊗[k] B) : productOperator H f
    ((Φ.withCoefficients hΦ H).coeff (Algebra.TensorProduct.map (AlgHom.id k H) i s)) =
      1 ⊗ₜ mulOperator s := by
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero, tmul_zero]
  | add s t hs ht => simp only [map_add, hs, ht, tmul_add]
  | tmul h b =>
    refine (productOperator_tmul (hi b) h).trans (congrArg (1 ⊗ₜ[k] ·) ?_)
    exact Subtype.ext (TensorProduct.ext' fun h' b' =>
      (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm)

variable {c : CoordinateSystem k B (Fin n)} (hc : ∀ j, f (Φ.op j) = 1 ⊗ₜ (c.deriv j).toOperator)

include hc

/-- **Combinations of the coordinate fields** are operators of order one. -/
theorem exists_productOperator_nf_eq (s : Fin n → H ⊗[k] B) :
    ∃ p : MvPolynomial (Fin n) (H ⊗[k] C), p.IsHomogeneous 1 ∧
      productOperator H f ((Φ.withCoefficients hΦ H).nf p) =
        1 ⊗ₜ ∑ j, mulOperator (s j) * ((c.deriv j).onSecondFactor (A := H)).toOperator := by
  refine ⟨∑ j, MvPolynomial.C (Algebra.TensorProduct.map (AlgHom.id k H) i (s j)) * X j,
    .sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _, ?_⟩
  rw [map_sum, map_sum, tmul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [DifferentialFrame.nf_C_mul, DifferentialFrame.nf_X, map_mul, productOperator_coeff H hΦ hi]
  have h1 : productOperator H f ((Φ.withCoefficients hΦ H).op j) =
      1 ⊗ₜ ((c.deriv j).onSecondFactor (A := H)).toOperator := by
    refine (productOperator_tmul (hc j) 1).trans (congrArg (1 ⊗ₜ[k] ·) ?_)
    exact Subtype.ext (TensorProduct.ext' fun h' b' => congrArg (· ⊗ₜ[k] _) (one_mul h'))
  rw [h1, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

end Ring

variable {k H A B E : Type u} [Field k] [CommRing H] [Algebra k H] [CommRing A] [Algebra k A]
  [CommRing B] [Algebra k B] [Ring E] [Algebra k E] (f : E →ₐ[k] A ⊗[k] differentialOperators k B)
  {M : ModuleCat.{u} (differentialOperators k (H ⊗[k] B))} (β : A →ₐ[k] End M)

/-- A module over the operators on a product as a module over those that are linear over the
functions on the first factor, with coefficients in an algebra that acts on it. -/
@[reducible] def productModule : Module (H ⊗[k] E) M :=
  letI := coefficientModule β
  Module.compHom M (productOperator H f).toRingHom

variable {f β}

/-- An operator with a coefficient acts through both. -/
theorem tmul_smul_productModule {y : H ⊗[k] E} {a : A} {P : differentialOperators k (H ⊗[k] B)}
    (h : productOperator H f y = a ⊗ₜ P) (x : M) :
    letI := productModule f β
    y • x = (β a).hom (P • x) :=
  letI := coefficientModule β
  (congrArg (· • x) h).trans (tmul_smul_coefficientModule β a P x)

/-- An operator on the product acts as it does on the module. -/
theorem smul_productModule {y : H ⊗[k] E} {P : differentialOperators k (H ⊗[k] B)}
    (h : productOperator H f y = 1 ⊗ₜ P) (x : M) :
    letI := productModule f β
    y • x = P • x := by
  refine (tmul_smul_productModule (β := β) h x).trans ?_
  rw [map_one]
  rfl

/-- **Fields on the first factor** act as derivations. -/
theorem toOperator_smul_productModule (v : Derivation k H H) (h : H) (d : E) (x : M) :
    letI := productModule f β
    (v.onFirstFactor (B := B)).toOperator • (h ⊗ₜ[k] d) • x =
      (v h ⊗ₜ[k] d) • x + (h ⊗ₜ[k] d) • (v.onFirstFactor (B := B)).toOperator • x := by
  let _ := coefficientModule β
  have h1 (x : M) : (1 ⊗ₜ (v.onFirstFactor (B := B)).toOperator :
      A ⊗[k] differentialOperators k (H ⊗[k] B)) • x =
        (v.onFirstFactor (B := B)).toOperator • x := by
    refine (tmul_smul_coefficientModule β 1 _ x).trans ?_
    rw [map_one]
    rfl
  have h2 := Module.smul_smul_of_mul_eq (AlgHom.one_tmul_mul_tensorCoefficients (A := A)
    (toOperator_mul_firstLinearOperator v) h (f d)) x
  exact (h1 _).symm.trans (h2.trans (congrArg (fun z => productOperator H f (v h ⊗ₜ d) • x +
    productOperator H f (h ⊗ₜ d) • z) (h1 x)))

end DerivedGeometry
