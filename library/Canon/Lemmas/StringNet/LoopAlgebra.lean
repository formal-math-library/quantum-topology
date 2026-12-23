/-
The regular element of a spherical fusion category absorbs every object.
-/
import Canon.Lemmas.StringNet.SphericalFusion
import Canon.Lemmas.Semisimple.Split
import Canon.Lemmas.Semisimple.Fusion
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.PivotalTrace
import Canon.Lemmas.TensorCat.SphericalDimNeZero

/-!
# The regular element of a spherical fusion category

Let `C` be a spherical fusion category over an algebraically closed field `k`, with classes of
simple objects `a` of dimensions `d a`.  A function `L` from the objects of `C` to a `k`-module
is *additive* when its value at an object `X` is the sum over the classes `b` of the
multiplicity `dim Hom(b, X)` times its value at `b`; this holds as soon as `L` takes a direct
sum of simple objects to the sum of its values at the summands
(`StringNet.eq_sum_finrank_smul_of_additive`).  Such a function factors through the Grothendieck
ring of `C`, and the results of this file are the properties of the regular element
`∑ a, d a • [a]` of that ring, read through `L`:

* `StringNet.sum_scalarDim_mul_finrank_tensor_left`,
  `StringNet.sum_scalarDim_mul_finrank_tensor_right`: the counts
  `∑ a, d a * dim Hom(b, Y ⊗ a) = d Y * d b = ∑ a, d a * dim Hom(b, a ⊗ Y)`;
* `StringNet.sum_scalarDim_smul_tensor_left`, `StringNet.sum_scalarDim_smul_tensor_right`: the
  regular element absorbs every object, `∑ a, d a • L (Y ⊗ a) = d Y • ∑ a, d a • L a` and the
  same for `a ⊗ Y`;
* `StringNet.isIdempotentElem_loopProjector'`, `StringNet.loopProjector_mul'`,
  `StringNet.mul_loopProjector'`: for an additive function `L` to the endomorphisms of a module
  with `L X * L Y = L (Y ⊗ X)`, the operator `(∑ a, d a ^ 2)⁻¹ • ∑ a, d a • L a` is idempotent
  and absorbs every `L Y`, on both sides.

In the string-net model `L Y` is the operator that adds a loop coloured by `Y` around a puncture
of a surface, and the idempotent is the projector of Levin and Wen at that puncture.
-/

universe w v u

namespace StringNet

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple TensorCat StateSum

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

section Fintype

variable [Fintype (SimpleClass C)]

omit [IsSpherical C] in
/-- In a pivotal fusion category, the dimension of an object is the sum over the classes `a` of
simple objects of the dimension of `a` times the dimension of the space of morphisms from the
object to `a`. -/
theorem scalarDim_eq_sum_mul_finrank (X : C) :
    PivotalCategoryB.scalarDim k X = ∑ a : SimpleClass C,
      PivotalCategoryB.scalarDim k a.out * (Module.finrank k (X ⟶ a.out) : k) := by
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := fun X Y => IsLocallyFinite.finite_hom X Y
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsFusion.unit_end
  have h := (isSplittingFamily_out k (C := C)).tr_id_eq_sum (scalarTraceForm k)
    (fun X Y f g => scalarTraceForm_comp_comm k f g) X
  simpa only [scalarTraceForm_id k hunit] using h

/-- In a spherical fusion category, the sum over the classes `a` of simple objects of the
dimension of `a` times the dimension of the space of morphisms `b ⟶ Y ⊗ a` is the product of the
dimensions of `Y` and of `b`. -/
theorem sum_scalarDim_mul_finrank_tensor_left (b : SimpleClass C) (Y : C) :
    ∑ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out *
        (Module.finrank k (b.out ⟶ Y ⊗ a.out) : k) =
      PivotalCategoryB.scalarDim k Y * PivotalCategoryB.scalarDim k b.out := by
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsFusion.unit_end
  have h1 : ∀ a : SimpleClass C, Module.finrank k (b.out ⟶ Y ⊗ a.out) =
      Module.finrank k ((Yᘁ : C) ⊗ b.out ⟶ a.out) := fun a =>
    (Semisimple.tensorLeftHomLinearEquiv (k := k) b.out Y (Yᘁ : C) a.out).finrank_eq.symm
  simp_rw [h1]
  rw [← scalarDim_eq_sum_mul_finrank, PivotalCategoryB.scalarDim_tensor k hunit,
    PivotalCategoryB.scalarDim_rightDual_of_isSpherical k hunit]

/-- In a spherical fusion category, the sum over the classes `a` of simple objects of the
dimension of `a` times the dimension of the space of morphisms `b ⟶ a ⊗ Y` is the product of the
dimensions of `Y` and of `b`. -/
theorem sum_scalarDim_mul_finrank_tensor_right (b : SimpleClass C) (Y : C) :
    ∑ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out *
        (Module.finrank k (b.out ⟶ a.out ⊗ Y) : k) =
      PivotalCategoryB.scalarDim k Y * PivotalCategoryB.scalarDim k b.out := by
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsFusion.unit_end
  let _ : ExactPairing (Yᘁ : C) Y := PivotalCategoryB.leftDualPairing Y
  have h1 : ∀ a : SimpleClass C, Module.finrank k (b.out ⟶ a.out ⊗ Y) =
      Module.finrank k (b.out ⊗ (Yᘁ : C) ⟶ a.out) := fun a =>
    (Semisimple.tensorRightHomLinearEquiv (k := k) b.out (Yᘁ : C) Y a.out).finrank_eq.symm
  simp_rw [h1]
  rw [← scalarDim_eq_sum_mul_finrank, PivotalCategoryB.scalarDim_tensor k hunit,
    PivotalCategoryB.scalarDim_rightDual_of_isSpherical k hunit, mul_comm]

variable {M : Type*} [AddCommGroup M]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] in
/-- A function on the objects of a fusion category that takes a direct sum of simple objects to
the sum of its values at the summands takes an object to the sum, over the classes `b` of simple
objects, of the multiplicity of `b` in the object times its value at `b`. -/
theorem eq_sum_finrank_smul_of_additive (L : C → M)
    (hL : ∀ (X : C) (D : Decomposition (fun a : SimpleClass C => a.out) X),
      L X = ∑ t, L (D.idx t).out) (X : C) :
    L X = ∑ b : SimpleClass C, Module.finrank k (b.out ⟶ X) • L b.out := by
  have hker : Limits.HasKernels C := IsLocallyFinite.hasKernels k C
  obtain ⟨D⟩ := nonempty_decomposition_out k X
  rw [hL X D, D.sum_idx (k := k) SimpleClass.homOrthogonal_out
    (fun a f => IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f)
    SimpleClass.id_out_ne_zero fun a => L a.out]

variable [Module k M]

/-- **The regular element absorbs every object, on the left.**  For an additive function `L` on
the objects of a spherical fusion category, the sum over the classes `a` of simple objects of
the dimension of `a` times the value of `L` at `Y ⊗ a` is the dimension of `Y` times the sum of
the dimension of `a` times the value of `L` at `a`. -/
theorem sum_scalarDim_smul_tensor_left (L : C → M)
    (hL : ∀ X : C, L X = ∑ b : SimpleClass C, Module.finrank k (b.out ⟶ X) • L b.out) (Y : C) :
    ∑ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out • L (Y ⊗ a.out) =
      PivotalCategoryB.scalarDim k Y •
        ∑ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out • L a.out := by
  simp_rw [fun a : SimpleClass C => hL (Y ⊗ a.out), ← Nat.cast_smul_eq_nsmul k,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_smul, sum_scalarDim_mul_finrank_tensor_left]

/-- **The regular element absorbs every object, on the right.**  For an additive function `L` on
the objects of a spherical fusion category, the sum over the classes `a` of simple objects of
the dimension of `a` times the value of `L` at `a ⊗ Y` is the dimension of `Y` times the sum of
the dimension of `a` times the value of `L` at `a`. -/
theorem sum_scalarDim_smul_tensor_right (L : C → M)
    (hL : ∀ X : C, L X = ∑ b : SimpleClass C, Module.finrank k (b.out ⟶ X) • L b.out) (Y : C) :
    ∑ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out • L (a.out ⊗ Y) =
      PivotalCategoryB.scalarDim k Y •
        ∑ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out • L a.out := by
  simp_rw [fun a : SimpleClass C => hL (a.out ⊗ Y), ← Nat.cast_smul_eq_nsmul k,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_smul, sum_scalarDim_mul_finrank_tensor_right]

end Fintype

section Operators

variable {Q : Type*} [AddCommGroup Q] [Module k Q] (L : C → Module.End k Q)

/-- The sum over the classes `a` of simple objects of the dimension of `a` times the operator
of `a`, divided by the sum of the squares of the dimensions: the operator that adds to a
string-net a loop coloured by the regular element, normalised. -/
noncomputable def loopProjector : Module.End k Q :=
  (PivotalCategoryB.categoryDim k fun a : SimpleClass C => a.out)⁻¹ •
    ∑ᶠ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out • L a.out

/-- If `L Y * L a` is the operator of a tensor product of `Y` and `a`, in one of the two orders
and the same for all simple `a`, then `L Y` composed with the normalised regular operator is the
dimension of `Y` times that operator. -/
theorem mul_loopProjector_of_forall
    (hL : ∀ X : C, L X = ∑ᶠ b : SimpleClass C, Module.finrank k (b.out ⟶ X) • L b.out) (Y : C)
    (hmul : (∀ a : SimpleClass C, L Y * L a.out = L (Y ⊗ a.out)) ∨
      ∀ a : SimpleClass C, L Y * L a.out = L (a.out ⊗ Y)) :
    L Y * loopProjector k L = PivotalCategoryB.scalarDim k Y • loopProjector k L := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  simp only [finsum_eq_sum_of_fintype] at hL
  rw [loopProjector, finsum_eq_sum_of_fintype, mul_smul_comm, smul_comm, Finset.mul_sum]
  congr 1
  rcases hmul with hmul | hmul
  · rw [← sum_scalarDim_smul_tensor_left k L hL Y]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_smul_comm, hmul]
  · rw [← sum_scalarDim_smul_tensor_right k L hL Y]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_smul_comm, hmul]

/-- If `L a * L Y` is the operator of a tensor product of `a` and `Y`, in one of the two orders
and the same for all simple `a`, then the normalised regular operator composed with `L Y` is the
dimension of `Y` times that operator. -/
theorem loopProjector_mul_of_forall
    (hL : ∀ X : C, L X = ∑ᶠ b : SimpleClass C, Module.finrank k (b.out ⟶ X) • L b.out) (Y : C)
    (hmul : (∀ a : SimpleClass C, L a.out * L Y = L (a.out ⊗ Y)) ∨
      ∀ a : SimpleClass C, L a.out * L Y = L (Y ⊗ a.out)) :
    loopProjector k L * L Y = PivotalCategoryB.scalarDim k Y • loopProjector k L := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  simp only [finsum_eq_sum_of_fintype] at hL
  rw [loopProjector, finsum_eq_sum_of_fintype, smul_mul_assoc, smul_comm, Finset.sum_mul]
  congr 1
  rcases hmul with hmul | hmul
  · rw [← sum_scalarDim_smul_tensor_right k L hL Y]
    exact Finset.sum_congr rfl fun a _ => by rw [smul_mul_assoc, hmul]
  · rw [← sum_scalarDim_smul_tensor_left k L hL Y]
    exact Finset.sum_congr rfl fun a _ => by rw [smul_mul_assoc, hmul]

/-- For an additive function `L` to the endomorphisms of a module with `L X * L Y = L (Y ⊗ X)`,
the operator `L Y` composed with the normalised regular operator is the dimension of `Y` times
that operator. -/
theorem mul_loopProjector'
    (hL : ∀ X : C, L X = ∑ᶠ b : SimpleClass C, Module.finrank k (b.out ⟶ X) • L b.out)
    (hmul : ∀ X Y : C, L X * L Y = L (Y ⊗ X)) (Y : C) :
    L Y * loopProjector k L = PivotalCategoryB.scalarDim k Y • loopProjector k L :=
  mul_loopProjector_of_forall k L hL Y (Or.inr fun a => hmul Y a.out)

/-- For an additive function `L` to the endomorphisms of a module with `L X * L Y = L (Y ⊗ X)`,
the normalised regular operator composed with `L Y` is the dimension of `Y` times that
operator. -/
theorem loopProjector_mul'
    (hL : ∀ X : C, L X = ∑ᶠ b : SimpleClass C, Module.finrank k (b.out ⟶ X) • L b.out)
    (hmul : ∀ X Y : C, L X * L Y = L (Y ⊗ X)) (Y : C) :
    loopProjector k L * L Y = PivotalCategoryB.scalarDim k Y • loopProjector k L :=
  loopProjector_mul_of_forall k L hL Y (Or.inr fun a => hmul a.out Y)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- If the normalised regular operator absorbs the operators of the simple objects, then it is
idempotent, over a field of characteristic zero. -/
theorem isIdempotentElem_loopProjector_of_forall [CharZero k]
    (h : ∀ a : SimpleClass C, L a.out * loopProjector k L =
      PivotalCategoryB.scalarDim k a.out • loopProjector k L) :
    IsIdempotentElem (loopProjector k L) := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hD := PivotalCategoryB.categoryDim_out_ne_zero k (C := C)
  have hT : ∀ T : Module.End k Q, loopProjector k L * T =
      (PivotalCategoryB.categoryDim k fun a : SimpleClass C => a.out)⁻¹ •
        ∑ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out • (L a.out * T) := fun T => by
    rw [loopProjector, finsum_eq_sum_of_fintype, smul_mul_assoc, Finset.sum_mul]
    simp_rw [smul_mul_assoc]
  have hsum : ∑ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out *
      PivotalCategoryB.scalarDim k a.out =
      PivotalCategoryB.categoryDim k fun a : SimpleClass C => a.out := by
    rw [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun a _ => (sq _).symm
  unfold IsIdempotentElem
  rw [hT]
  simp_rw [h, smul_smul]
  rw [← Finset.sum_smul, smul_smul, hsum, inv_mul_cancel₀ hD, one_smul]

/-- **The projector of a loop action**, for the other order of composition.  For an additive
function `L` to the endomorphisms of a module with `L X * L Y = L (Y ⊗ X)`, over a field of
characteristic zero, the normalised regular operator `(∑ a, d a ^ 2)⁻¹ • ∑ a, d a • L a` is
idempotent. -/
theorem isIdempotentElem_loopProjector' [CharZero k]
    (hL : ∀ X : C, L X = ∑ᶠ b : SimpleClass C, Module.finrank k (b.out ⟶ X) • L b.out)
    (hmul : ∀ X Y : C, L X * L Y = L (Y ⊗ X)) : IsIdempotentElem (loopProjector k L) :=
  isIdempotentElem_loopProjector_of_forall k L fun a => mul_loopProjector' k L hL hmul a.out

end Operators

end StringNet
