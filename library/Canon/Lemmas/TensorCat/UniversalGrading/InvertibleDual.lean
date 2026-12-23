/-
The universal grading group of a non-degenerate braided fusion category is the character group
of its group of invertible objects.
-/
import Canon.Lemmas.TensorCat.UniversalGrading.Centralizer
import Canon.Lemmas.TensorCat.UniversalGrading.InvertibleClasses

/-!
# The universal grading group and the invertible objects

Let `C` be a braided fusion category with trivial Müger centre over an algebraically closed
field of characteristic zero.

* `TensorCat.exists_mulEquiv_monoidHom_of_universalDegree`: the group of a surjective degree
  whose kernel consists of the adjoint classes is isomorphic to the character group of the
  group of isomorphism classes of invertible objects.
* `TensorCat.exists_mulEquiv_monoidHom_of_universalGrading`: the same for the group of a
  faithful grading whose component of degree `1` is the adjoint part.

* `TensorCat.finite_units_skeleton`: a fusion category has finitely many classes of invertible
  objects.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] [BraidedCategory C]

/-- **The universal grading group of a non-degenerate braided fusion category.**  The group of a
surjective degree on the simple classes that is multiplicative on the fusion rule and takes the
value `1` exactly on the adjoint classes is isomorphic to the character group of the group of
isomorphism classes of invertible objects. -/
theorem exists_mulEquiv_monoidHom_of_universalDegree {U : Type*} [Group U]
    (hC : HasTrivialMugerCenter C) (deg : SimpleClass C → U) (hd : Function.Surjective deg)
    (hmul : ∀ x y z : SimpleClass C,
      fusionCoeff k x.out y.out z.out ≠ 0 → deg z = deg x * deg y)
    (hone : ∀ a, deg a = 1 ↔ a ∈ adjointClasses k C) :
    ∃ e : U ≃* ((Skeleton C)ˣ →* kˣ), ∀ (a : SimpleClass C) (g : (Skeleton C)ˣ),
      ((e (deg a) g : kˣ) : k) = monodromyScalar k ((fromSkeleton C).obj g.1) a.out :=
  exists_mulEquiv_monoidHom_unitsSkeleton k hC deg hd
    (fun x y z f hf => hmul x y z ((exists_hom_ne_zero_iff k z _).1 ⟨f, hf⟩))
    fun a => by
      rw [centralizer_maximalPointedSubcategory k hC, hone]
      exact (ofSimpleClasses_out_iff k _ a).symm

/-- The group of a faithful grading of a non-degenerate braided fusion category whose component
of degree `1` is the adjoint part is isomorphic to the character group of the group of
isomorphism classes of invertible objects: the double braiding of an invertible object with an
object of degree `u` is the scalar that the character of `u` takes at its class. -/
theorem exists_mulEquiv_monoidHom_of_universalGrading {U : Type*} [Group U]
    (hC : HasTrivialMugerCenter C) (γ : Grading U C) (hγ : γ.IsFaithful)
    (h1 : γ.component 1 = adjointPart k C) :
    ∃ e : U ≃* ((Skeleton C)ˣ →* kˣ), ∀ (g : (Skeleton C)ˣ) (u : U) (X : C), γ.component u X →
      (β_ ((fromSkeleton C).obj g.1) X).hom ≫ (β_ X ((fromSkeleton C).obj g.1)).hom =
        ((e u g : kˣ) : k) • 𝟙 ((fromSkeleton C).obj g.1 ⊗ X) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨d, hd, hcomp, hfaith⟩ := γ.exists_simpleClassDegree k
  obtain ⟨e, he⟩ := exists_mulEquiv_monoidHom_of_universalDegree k hC d (hfaith.1 hγ) hd
    fun a => by
      refine Iff.trans ?_ (ofSimpleClasses_out_iff k (adjointClasses k C) a)
      change _ ↔ adjointPart k C a.out
      rw [← h1, hcomp]
      exact (ofSimpleClasses_out_iff k {b | d b = 1} a).symm
  refine ⟨e, fun g u X hX => ?_⟩
  have hg : IsInvertible ((fromSkeleton C).obj g.1) := by
    refine (exists_exactPairing_isIso_iff _).2 ((isUnit_toSkeleton_iff _).1 ?_)
    rw [toSkeleton_fromSkeleton_obj]
    exact g.isUnit
  obtain ⟨D⟩ := nonempty_decomposition_out k X
  have hi : ∀ i, d (D.idx i) = u := fun i => by
    rw [hcomp] at hX
    exact hX _ ⟨D.ι i, fun h0 => by
      apply SimpleClass.id_out_ne_zero (D.idx i)
      rw [← D.ι_π i, h0, zero_comp]⟩
  rw [← Category.id_comp ((β_ _ X).hom ≫ _), ← whiskerLeft_id, ← D.total, whiskerLeft_sum,
    Preadditive.sum_comp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [whiskerLeft_comp, Category.assoc, doubleBraiding_naturality_right,
    reassoc_of% monodromyScalar_spec (k := k) hg, ← he, hi, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul]

omit [CharZero k] [BraidedCategory C] in
include k in
/-- A fusion category over an algebraically closed field has finitely many isomorphism classes
of invertible objects. -/
theorem finite_units_skeleton : Finite (Skeleton C)ˣ := by
  have := SimpleClass.finite_of_isFiniteAbelian k C
  have := IsFusion.simple_unit k C
  have hsimple : ∀ a : (Skeleton C)ˣ, Simple ((fromSkeleton C).obj a.1) := fun a => by
    have ha : IsInvertible ((fromSkeleton C).obj a.1) := by
      refine (exists_exactPairing_isIso_iff _).2 ((isUnit_toSkeleton_iff _).1 ?_)
      rw [toSkeleton_fromSkeleton_obj]
      exact a.isUnit
    have := ha.simple_tensor_left k (𝟙_ C)
    exact Simple.of_iso (ρ_ _).symm
  refine Finite.of_injective (fun a => @SimpleClass.mk C _ _ _ (hsimple a)) fun a b h => ?_
  obtain ⟨i⟩ := (@SimpleClass.mk_eq_mk_iff C _ _ _ _ (hsimple a) (hsimple b)).1 h
  have h' := congr_toSkeleton_of_iso i
  rw [toSkeleton_fromSkeleton_obj, toSkeleton_fromSkeleton_obj] at h'
  exact Units.ext h'

end TensorCat
