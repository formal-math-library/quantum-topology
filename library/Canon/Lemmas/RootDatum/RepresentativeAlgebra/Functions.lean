import Canon.Lemmas.RootDatum.RepresentativeAlgebra.Weighted
import Canon.RingTheory.HopfAlgebra.PointDerivation

/-!
# The Hopf algebra of a based root datum

The matrix coefficients of the weighted representations of a based root datum form a commutative
Hopf algebra, the functions on the split reductive group with that root datum in characteristic
zero. Every element of the free Lie algebra on the operators gives a point derivation of it.

## Main definitions and results

* `RootPairing.Base.FunctionRing`: the Hopf algebra.
* `RootPairing.Base.FunctionRing.coefficient`: a matrix coefficient as a function.
* `RootPairing.Base.FunctionRing.lieMap`: the map from the free Lie algebra to the Lie algebra
  of the group.
-/

noncomputable section

open Function CategoryTheory MonoidalCategory WithConv
open scoped TensorProduct

attribute [local instance] UniversalEnvelopingAlgebra.hopfAlgebra
namespace RootPairing.Base

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  (k : Type u) [Field k] [CharZero k] (b : P.Base)

omit [CharZero k] in
/-- The coproduct of the generating algebra is cocommutative. -/
theorem isCocomm_genAlgebra : Coalgebra.IsCocomm k (b.genAlgebra k) := by
  constructor
  refine LinearMap.ext fun a => ?_
  show TensorProduct.comm k _ _ (UniversalEnvelopingAlgebra.hopfAlgebra.comul k _ a) =
    UniversalEnvelopingAlgebra.hopfAlgebra.comul k _ a
  have h : (Algebra.TensorProduct.comm k (b.genAlgebra k) (b.genAlgebra k)).toAlgHom.comp
      (UniversalEnvelopingAlgebra.hopfAlgebra.comul k _) =
        UniversalEnvelopingAlgebra.hopfAlgebra.comul k _ :=
    UniversalEnvelopingAlgebra.hopfAlgebra.algHom_ext k _ fun x => by
      rw [AlgHom.comp_apply, UniversalEnvelopingAlgebra.hopfAlgebra.comul_ι]
      show Algebra.TensorProduct.comm k _ _ _ = _
      rw [map_add, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul, add_comm]
  exact AlgHom.congr_fun h a

/-- The span of the matrix coefficients of the weighted representations. -/
def representativeSubalgebra : Subalgebra k (WithConv (b.genAlgebra k →ₗ[k] k)) :=
  Hopf.FDRep.coeffSubalgebra (b.IsWeighted (k := k))

/-- It is closed under the coproduct and the antipode. -/
theorem isClosed_representativeSubalgebra :
    Hopf.DualSubalgebra.IsClosed (b.representativeSubalgebra k) :=
  Hopf.FDRep.isClosed_coeffSubalgebra fun _ h => h.dual

/-- **The functions on the split group of a based root datum**: the matrix coefficients of its
weighted representations. -/
def FunctionRing : Type _ := b.representativeSubalgebra k

namespace FunctionRing

/-- The ring structure: convolution of linear forms, commutative as the coproduct of the
generating algebra is cocommutative. -/
@[implicit_reducible]
def commRing : CommRing (b.FunctionRing k) :=
  { (inferInstance : Ring (b.representativeSubalgebra k)) with
    mul_comm := fun f g => by
      have := b.isCocomm_genAlgebra k
      exact Subtype.ext (mul_comm (f.1 : WithConv (b.genAlgebra k →ₗ[k] k)) g.1) }

instance : CommRing (b.FunctionRing k) := commRing k b

/-- The algebra structure. -/
@[implicit_reducible]
def algebra : Algebra k (b.FunctionRing k) :=
  (b.representativeSubalgebra k).algebra

instance : Algebra k (b.FunctionRing k) := algebra k b

instance : Module k (b.FunctionRing k) := (algebra k b).toModule

/-- The Hopf algebra structure: the transpose of that of the generating algebra. -/
@[implicit_reducible]
def hopfAlgebra : HopfAlgebra k (b.FunctionRing k) :=
  Hopf.DualSubalgebra.hopfAlgebra (b.representativeSubalgebra k)
    (b.isClosed_representativeSubalgebra k)

instance : HopfAlgebra k (b.FunctionRing k) := hopfAlgebra k b

/-- The linear form on the generating algebra under a function. -/
def toForm : b.FunctionRing k →ₗ[k] Module.Dual k (b.genAlgebra k) :=
  Hopf.DualSubalgebra.val (b.representativeSubalgebra k)

omit [CharZero k] in
/-- A function is determined by its linear form. -/
theorem toForm_injective : Injective (toForm k b) :=
  Hopf.DualSubalgebra.val_injective (b.representativeSubalgebra k)

variable {k b}

omit [CharZero k] in
/-- Two functions with the same values are equal. -/
theorem ext {f g : b.FunctionRing k} (h : ∀ u, toForm k b f u = toForm k b g u) : f = g :=
  toForm_injective k b (LinearMap.ext h)

/-- The matrix coefficient of a weighted representation at `v` and `φ`. -/
def coefficient {M : Hopf.FDRep k (b.genAlgebra k)} (hM : b.IsWeighted M) (v : M.V)
    (φ : Module.Dual k M.V) : b.FunctionRing k :=
  ⟨toConv (M.coeff v φ), Hopf.FDRep.toConv_coeff_mem_coeffSpan hM v φ⟩

omit [CharZero k] in
/-- The values of a matrix coefficient. -/
theorem toForm_coefficient {M : Hopf.FDRep k (b.genAlgebra k)} (hM : b.IsWeighted M) (v : M.V)
    (φ : Module.Dual k M.V) (u : b.genAlgebra k) :
    toForm k b (coefficient hM v φ) u = φ (M.ρ u v) :=
  rfl

omit [CharZero k] in
/-- The matrix coefficients span the functions. -/
theorem induction {p : b.FunctionRing k → Prop}
    (coeff : ∀ (M : Hopf.FDRep k (b.genAlgebra k)) (hM : b.IsWeighted M) v φ,
      p (coefficient hM v φ))
    (zero : p 0) (add : ∀ f g, p f → p g → p (f + g)) (smul : ∀ (c : k) f, p f → p (c • f))
    (f : b.FunctionRing k) : p f := by
  obtain ⟨f, hf⟩ := f
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨M, hM, v, φ, rfl⟩ := hx
    exact coeff M hM v φ
  | zero => exact zero
  | add x y _ _ hx hy => exact add _ _ hx hy
  | smul c x _ hx => exact smul c _ hx

/-- The counit is the value at `1`. -/
theorem counit_apply (f : b.FunctionRing k) :
    Coalgebra.counit (R := k) f = toForm k b f 1 :=
  rfl

/-- The form on pairs of elements under a tensor of two functions. -/
def tensorForm : b.FunctionRing k ⊗[k] b.FunctionRing k →ₗ[k]
    Module.Dual k (b.genAlgebra k ⊗[k] b.genAlgebra k) :=
  TensorProduct.dualDistrib k _ _ ∘ₗ TensorProduct.map (toForm k b) (toForm k b)

/-- The coproduct is the transpose of the product. -/
theorem tensor_comul (f : b.FunctionRing k) (x y : b.genAlgebra k) :
    tensorForm (Coalgebra.comul (R := k) f) (x ⊗ₜ[k] y) = toForm k b f (x * y) :=
  Hopf.DualSubalgebra.tensor_comul (b.isClosed_representativeSubalgebra k) f x y

omit [CharZero k] in
/-- The product at an element of the Lie algebra obeys the rule of Leibniz. -/
theorem toForm_mul_ι (f g : b.FunctionRing k)
    (x : FreeLieAlgebra k (b.support ⊕ b.support ⊕ Y)) :
    toForm k b (f * g) (UniversalEnvelopingAlgebra.ι k x) =
      toForm k b f 1 * toForm k b g (UniversalEnvelopingAlgebra.ι k x) +
        toForm k b f (UniversalEnvelopingAlgebra.ι k x) * toForm k b g 1 := by
  refine (Hopf.DualSubalgebra.val_mul (O := b.representativeSubalgebra k) f g _).trans ?_
  rw [show Coalgebra.comul (R := k) (UniversalEnvelopingAlgebra.ι k x) =
      UniversalEnvelopingAlgebra.ι k x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] UniversalEnvelopingAlgebra.ι k x from
    UniversalEnvelopingAlgebra.hopfAlgebra.comul_ι k _ x, map_add, map_add, TensorProduct.map_tmul,
    TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.mul'_apply, add_comm]
  rfl

/-- Convolution of values at elements is the value at the product. -/
theorem convMul_eval (x y : b.genAlgebra k) :
    (toConv ((toForm k b).flip x) * toConv ((toForm k b).flip y) :
        WithConv (b.FunctionRing k →ₗ[k] k)) = toConv ((toForm k b).flip (x * y)) := by
  refine WithConv.ext (LinearMap.ext fun f => ?_)
  rw [LinearMap.convMul_apply]
  show LinearMap.mul' k k (TensorProduct.map ((toForm k b).flip x) ((toForm k b).flip y) _) =
    toForm k b f (x * y)
  rw [← tensor_comul f x y]
  induction Coalgebra.comul (R := k) f using TensorProduct.induction_on with
  | zero => simp
  | tmul a c => rfl
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

attribute [local instance 100] LieRing.ofAssociativeRing in
omit [CharZero k] in
/-- The inclusion of the free Lie algebra sends brackets to commutators. -/
theorem ι_lie (x y : FreeLieAlgebra k (b.support ⊕ b.support ⊕ Y)) :
    (UniversalEnvelopingAlgebra.ι k ⁅x, y⁆ : b.genAlgebra k) =
      UniversalEnvelopingAlgebra.ι k x * UniversalEnvelopingAlgebra.ι k y -
        UniversalEnvelopingAlgebra.ι k y * UniversalEnvelopingAlgebra.ι k x := by
  rw [LieHom.map_lie, Ring.lie_def]

variable (k b)

/-- The point derivation of an element of the free Lie algebra on the operators. -/
def lieMap : FreeLieAlgebra k (b.support ⊕ b.support ⊕ Y) →ₗ⁅k⁆
    HopfAlgebra.PointDerivation k (b.FunctionRing k) where
  toFun x := HopfAlgebra.PointDerivation.mk
    ((toForm k b).flip (UniversalEnvelopingAlgebra.ι k x)) fun f g => by
      simp only [LinearMap.flip_apply, toForm_mul_ι, counit_apply]
  map_add' x y := HopfAlgebra.PointDerivation.ext fun f => by
    show toForm k b f (UniversalEnvelopingAlgebra.ι k (x + y)) =
      toForm k b f (UniversalEnvelopingAlgebra.ι k x) +
        toForm k b f (UniversalEnvelopingAlgebra.ι k y)
    rw [map_add, map_add]
  map_smul' c x := HopfAlgebra.PointDerivation.ext fun f => by
    show toForm k b f (UniversalEnvelopingAlgebra.ι k (c • x)) =
      c • toForm k b f (UniversalEnvelopingAlgebra.ι k x)
    rw [map_smul, map_smul]
  map_lie' {x y} := HopfAlgebra.PointDerivation.ext fun f => by
    rw [HopfAlgebra.PointDerivation.toForm_lie]
    show toForm k b f (UniversalEnvelopingAlgebra.ι k ⁅x, y⁆) =
      (toConv ((toForm k b).flip (UniversalEnvelopingAlgebra.ι k x)) *
        toConv ((toForm k b).flip (UniversalEnvelopingAlgebra.ι k y))) f -
      (toConv ((toForm k b).flip (UniversalEnvelopingAlgebra.ι k y)) *
        toConv ((toForm k b).flip (UniversalEnvelopingAlgebra.ι k x))) f
    rw [convMul_eval, convMul_eval, ι_lie, map_sub]
    rfl

/-- The values of `lieMap`. -/
theorem toForm_lieMap (x : FreeLieAlgebra k (b.support ⊕ b.support ⊕ Y))
    (f : b.FunctionRing k) :
    HopfAlgebra.PointDerivation.toForm k _ (lieMap k b x) f =
      toForm k b f (UniversalEnvelopingAlgebra.ι k x) :=
  rfl

end FunctionRing

end RootPairing.Base
