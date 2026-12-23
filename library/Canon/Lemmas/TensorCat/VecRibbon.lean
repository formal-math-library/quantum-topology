import Canon.TensorCat.Ribbon
import Canon.TensorCat.Scalar
import Canon.TensorCat.Simples
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.FDRep
import Canon.Lemmas.TensorCat.SignRep
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.Vec
import Canon.Lemmas.TensorCat.VecTrace
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# The trivial twist of a symmetric category, and of vector spaces

In a symmetric monoidal category the identity automorphism of the identity functor is a twist,
and a ribbon structure when the category has duals; the pairing `s(X, Y)` is then the dimension
of `X ⊗ Y`.  For the category of finite-dimensional vector spaces the trace with respect to
this twist is the usual trace of a linear map, so that dimensions are the dimensions of vector
spaces and `s(V, W) = dim V * dim W`.  There is exactly one class of simple objects, that of
the ground field.

In a symmetric category whose unit object has only scalar endomorphisms the pairing `s` with
respect to the trivial twist is the product of the dimensions, so the matrix of these pairings
on the classes of simple objects has rank at most one: it is degenerate as soon as there are
two classes (`TensorCat.not_nondegenerate_sPairing_refl_of_symmetric`).

Two further examples: multiplication by a unit scalar other than `1`, an automorphism of the
identity functor of a linear category that is not a twist (`TensorCat.smulAut`,
`TensorCat.not_isTwist_smulAut`); and the representations of the group `ℤˣ` with two
elements, a symmetric fusion category with two classes of simple objects
(`TensorCat.fdRep_intUnits_isFusion`, `TensorCat.fdRep_intUnits_exists_simpleClass_ne`).

These are the values that tests of notions on ribbon and modular categories quote for the
category of vector spaces and for symmetric categories.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory Module

section Symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- In a symmetric monoidal category the identity automorphism of the identity functor is a
twist. -/
theorem isTwist_refl_of_symmetric : IsTwist (Iso.refl (𝟭 C)) := by
  intro X Y
  simp only [Iso.refl_hom, NatTrans.id_app, Functor.id_obj]
  rw [MonoidalCategory.id_tensorHom_id, Category.comp_id, SymmetricCategory.symmetry]

variable [RightRigidCategory C]

/-- In a symmetric monoidal category with duals the identity automorphism of the identity
functor is a ribbon structure. -/
theorem isRibbon_refl_of_symmetric : IsRibbon (Iso.refl (𝟭 C)) :=
  ⟨isTwist_refl_of_symmetric, fun X => by
    simp only [Iso.refl_hom, NatTrans.id_app, Functor.id_obj]
    exact rightAdjointMate_id⟩

/-- In a symmetric monoidal category with duals and the trivial twist, the pairing of two
objects is the dimension of their tensor product. -/
theorem sPairing_refl_of_symmetric (X Y : C) :
    sPairing (Iso.refl (𝟭 C)) X Y = ribbonDim (Iso.refl (𝟭 C)) (X ⊗ Y) := by
  rw [sPairing, SymmetricCategory.symmetry, ribbonDim]

end Symmetric

section Vec

variable (k : Type u) [Field k]

/-- The trace of an endomorphism of a finite-dimensional vector space with respect to the
trivial twist is the trace of the linear map. -/
theorem fgModuleCat_ribbonTrace_refl (V : FGModuleCat.{u} k) (f : V ⟶ V) :
    ribbonTrace (Iso.refl (𝟭 (FGModuleCat.{u} k))) f =
      (LinearMap.trace k V f.hom.hom) • 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  rw [ribbonTrace_eq_braiding_comp_evaluation]
  simp only [Iso.refl_hom, NatTrans.id_app, Functor.id_obj, Category.comp_id]
  exact fgModuleCat_loop_braiding k V f

/-- The dimension of a finite-dimensional vector space with respect to the trivial twist is
its dimension as a vector space. -/
theorem fgModuleCat_ribbonDim_refl (V : FGModuleCat.{u} k) :
    ribbonDim (Iso.refl (𝟭 (FGModuleCat.{u} k))) V =
      (finrank k V : k) • 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  rw [ribbonDim, fgModuleCat_ribbonTrace_refl]
  congr 1
  exact LinearMap.trace_id k V

/-- The pairing of two finite-dimensional vector spaces with respect to the trivial twist is
the product of their dimensions. -/
theorem fgModuleCat_sPairing_refl (V W : FGModuleCat.{u} k) :
    sPairing (Iso.refl (𝟭 (FGModuleCat.{u} k))) V W =
      ((finrank k V : k) * (finrank k W : k)) • 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  rw [sPairing_refl_of_symmetric, fgModuleCat_ribbonDim_refl, ← Nat.cast_mul]
  congr 2
  exact Module.finrank_tensorProduct

/-- The identity of the unit object of the category of finite-dimensional vector spaces is
not zero. -/
theorem fgModuleCat_id_tensorUnit_ne_zero : 𝟙 (𝟙_ (FGModuleCat.{u} k)) ≠ 0 :=
  id_ne_zero_of_bijective_algebraMap fgModuleCat_unit_end

/-- The scalar of the dimension of a finite-dimensional vector space with respect to the
trivial twist is its dimension as a vector space. -/
theorem fgModuleCat_endScalar_ribbonDim_refl (V : FGModuleCat.{u} k) :
    endScalar k (ribbonDim (Iso.refl (𝟭 (FGModuleCat.{u} k))) V) = (finrank k V : k) := by
  rw [fgModuleCat_ribbonDim_refl]
  exact endScalar_smul_id k (fgModuleCat_id_tensorUnit_ne_zero k) _

/-- The scalar of the pairing of two finite-dimensional vector spaces with respect to the
trivial twist is the product of their dimensions. -/
theorem fgModuleCat_endScalar_sPairing_refl (V W : FGModuleCat.{u} k) :
    endScalar k (sPairing (Iso.refl (𝟭 (FGModuleCat.{u} k))) V W) =
      (finrank k V : k) * (finrank k W : k) := by
  rw [fgModuleCat_sPairing_refl]
  exact endScalar_smul_id k (fgModuleCat_id_tensorUnit_ne_zero k) _

/-- The scalar of the trivial twist on a non-zero finite-dimensional vector space is `1`. -/
theorem fgModuleCat_endScalar_refl_app (V : FGModuleCat.{u} k) (hV : 𝟙 V ≠ 0) :
    endScalar k ((Iso.refl (𝟭 (FGModuleCat.{u} k))).hom.app V) = 1 :=
  endScalar_id k hV

/-- Any two classes of simple finite-dimensional vector spaces are equal: every simple object
is isomorphic to the ground field. -/
theorem fgModuleCat_simpleClass_subsingleton : Subsingleton (SimpleClass (FGModuleCat.{u} k)) := by
  refine ⟨fun a b => SimpleClass.eq_of_nonempty_out_iso ?_⟩
  obtain ⟨e⟩ := fgModuleCat_simple_iso a.out
  obtain ⟨e'⟩ := fgModuleCat_simple_iso b.out
  exact ⟨e ≪≫ e'.symm⟩

/-- The class of the ground field is the only class of simple finite-dimensional vector
spaces. -/
@[reducible]
noncomputable def fgModuleCatSimpleClassUnique : Unique (SimpleClass (FGModuleCat.{u} k)) :=
  have := fgModuleCat_simpleClass_subsingleton k
  have := fgModuleCat_simple_field (k := k)
  Unique.mk' _ (h₁ := ⟨SimpleClass.mk (FGModuleCat.of k k)⟩)

/-- The chosen representative of every class of simple finite-dimensional vector spaces has
dimension one. -/
theorem fgModuleCat_finrank_simpleClass_out (a : SimpleClass (FGModuleCat.{u} k)) :
    finrank k a.out = 1 :=
  fgModuleCat_finrank_eq_one_of_simple a.out

end Vec

section RankOne

/-- A square matrix of the form `(d x * d y)` on a set with two distinct elements is
degenerate: it has rank at most one. -/
theorem not_nondegenerate_of_eq_mul {ι : Type*} {k : Type*} [Finite ι] [Field k] (d : ι → k)
    {a b : ι} (hab : a ≠ b) {M : Matrix ι ι k} (hM : ∀ x y, M x y = d x * d y) :
    ¬ M.Nondegenerate := by
  classical
  have := Fintype.ofFinite ι
  intro h
  have hr := Matrix.separatingRight_iff_forall_mulVec_eq_zero.mp h.separatingRight
  have key : ∀ v : ι → k, (∑ y, d y * v y = 0) → M.mulVec v = 0 := by
    intro v hv
    funext x
    simp only [Matrix.mulVec, dotProduct, hM, Pi.zero_apply, mul_assoc]
    rw [← Finset.mul_sum, hv, mul_zero]
  by_cases hb : d b = 0
  · have h1 := hr (Pi.single b 1) (key _ (by simp [Pi.single_apply, hb]))
    have h2 := congrFun h1 b
    simp at h2
  · have h1 := hr (Pi.single a (d b) - Pi.single b (d a)) (key _ (by
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring))
    have h2 := congrFun h1 a
    simp [hab] at h2
    exact hb h2

end RankOne

section SymmetricLinear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [SymmetricCategory C] [RightRigidCategory C]

/-- In a symmetric category whose unit object has only scalar endomorphisms, the pairing `s`
with respect to the trivial twist is the product of the dimensions, as scalars. -/
theorem endScalar_sPairing_refl_of_symmetric
    (hU : Function.Bijective (algebraMap k (End (𝟙_ C)))) (X Y : C) :
    endScalar k (sPairing (Iso.refl (𝟭 C)) X Y) =
      endScalar k (ribbonDim (Iso.refl (𝟭 C)) X) *
        endScalar k (ribbonDim (Iso.refl (𝟭 C)) Y) := by
  rw [sPairing_refl_of_symmetric, ribbonDim_tensor isTwist_refl_of_symmetric, endScalar_comp hU]

/-- In a symmetric category with at least two classes of simple objects, finitely many of
them, and only scalar endomorphisms of the unit object, the matrix of the pairings `s` of the
classes with respect to the trivial twist is degenerate. -/
theorem not_nondegenerate_sPairing_refl_of_symmetric [Finite (SimpleClass C)]
    (hU : Function.Bijective (algebraMap k (End (𝟙_ C)))) {a b : SimpleClass C} (hab : a ≠ b) :
    ¬ (Matrix.of fun x y : SimpleClass C =>
        endScalar k (sPairing (Iso.refl (𝟭 C)) x.out y.out)).Nondegenerate :=
  not_nondegenerate_of_eq_mul
    (fun x : SimpleClass C => endScalar k (ribbonDim (Iso.refl (𝟭 C)) x.out)) hab
    fun x y => endScalar_sPairing_refl_of_symmetric k hU x.out y.out

end SymmetricLinear

section Scalar

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]

/-- The automorphism of the identity functor of a linear category that multiplies every
object by a given unit of the ground field. -/
def smulAut (u : kˣ) : 𝟭 C ≅ 𝟭 C :=
  NatIso.ofComponents
    (fun X =>
      ⟨(u : k) • 𝟙 X, ((u⁻¹ : kˣ) : k) • 𝟙 X, by simp [smul_smul], by simp [smul_smul]⟩)
    (fun f => by simp)

/-- The component at `X` of the multiplication by `u` is `u • 𝟙 X`. -/
theorem smulAut_hom_app (u : kˣ) (X : C) : (smulAut k C u).hom.app X = (u : k) • 𝟙 X := rfl

variable {k C} in
/-- Multiplication by a unit other than `1` is not a twist on a braided linear category whose
unit object is not zero: a twist is the identity on the unit object. -/
theorem not_isTwist_smulAut [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [BraidedCategory C] (h1 : 𝟙 (𝟙_ C) ≠ 0) {u : kˣ} (hu : u ≠ 1) :
    ¬ IsTwist (smulAut k C u) := by
  intro h
  have h2 := h (𝟙_ C) (𝟙_ C)
  rw [smulAut_hom_app, smulAut_hom_app] at h2
  have h3 : (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 _ := by
    simp only [braiding_tensorUnit_left, Category.assoc]
    rw [← unitors_inv_equal]
    simp
  rw [← Category.assoc, h3, Category.id_comp, tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, id_whiskerRight, whiskerLeft_id, Linear.smul_comp,
    Linear.comp_smul, Category.comp_id, smul_smul] at h2
  have h4 : ((u : k) - u * u) • 𝟙 (𝟙_ C ⊗ 𝟙_ C) = 0 := by
    rw [sub_smul, ← h2, sub_self]
  have h5 : 𝟙 (𝟙_ C ⊗ 𝟙_ C) ≠ 0 := by
    intro h0
    apply h1
    have h6 : (λ_ (𝟙_ C)).inv ≫ 𝟙 (𝟙_ C ⊗ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C) := by
      simp
    rw [← h6, h0, Limits.zero_comp, Limits.comp_zero]
  rcases smul_eq_zero.mp h4 with h6 | h6
  · apply hu
    apply Units.ext
    have h7 : (u : k) * (1 - u) = 0 := by rw [mul_sub, mul_one]; exact h6
    rcases mul_eq_zero.mp h7 with h8 | h8
    · exact absurd h8 u.ne_zero
    · exact (sub_eq_zero.mp h8).symm
  · exact h5 h6

end Scalar

section IntUnits

variable (K : Type) [Field K]

/-- The finite-dimensional representations of the group `ℤˣ` with two elements over a field
in which `2 ≠ 0` form a fusion category. -/
theorem fdRep_intUnits_isFusion (h2 : (2 : K) ≠ 0) : IsFusion K (FDRep K ℤˣ) :=
  haveI : NeZero ((Nat.card ℤˣ : ℕ) : K) :=
    ⟨by rw [Nat.card_eq_fintype_card, Fintype.card_units_int]; exact_mod_cast h2⟩
  fdRep_isFusion K ℤˣ

/-- The category of representations of `ℤˣ` over a field in which `2 ≠ 0` has two distinct
classes of simple objects: those of the trivial line and of the sign line. -/
theorem fdRep_intUnits_exists_simpleClass_ne (h2 : (2 : K) ≠ 0) :
    ∃ a b : SimpleClass (FDRep K ℤˣ), a ≠ b := by
  have := characterLine_simple (intUnitsSign K)
  have := characterLine_simple (1 : ℤˣ →* K)
  refine ⟨SimpleClass.mk (characterLine (intUnitsSign K)),
    SimpleClass.mk (characterLine (1 : ℤˣ →* K)), fun h => ?_⟩
  obtain ⟨e⟩ := (SimpleClass.mk_eq_mk_iff _ _).mp h
  exact (characterLine_intUnitsSign_not_iso K h2).false e

/-- The matrix of the pairings `s` with respect to the trivial twist of the classes of simple
representations of `ℤˣ`, over a field in which `2 ≠ 0`, is degenerate. -/
theorem fdRep_intUnits_not_nondegenerate_sPairing_refl (h2 : (2 : K) ≠ 0)
    [Finite (SimpleClass (FDRep K ℤˣ))] :
    ¬ (Matrix.of fun x y : SimpleClass (FDRep K ℤˣ) =>
        endScalar K (sPairing (Iso.refl (𝟭 (FDRep K ℤˣ))) x.out y.out)).Nondegenerate := by
  obtain ⟨a, b, hab⟩ := fdRep_intUnits_exists_simpleClass_ne K h2
  exact not_nondegenerate_sPairing_refl_of_symmetric K (fdRep_unit_end_bijective K ℤˣ) hab

end IntUnits

end TensorCat
