import Canon.TensorCat.QuotientPivotal
import Canon.Lemmas.TensorCat.NegligibleQuotient
import Canon.Lemmas.TensorCat.IsotypicDecomposition
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.SemisimpleAbelian.Indecomposable
import Canon.Lemmas.SemisimpleAbelian.Fusion

/-!
# The semisimplification of an additive spherical category

Let `C` be an additive spherical category over an algebraically closed field whose idempotents
split and in which nilpotent endomorphisms have trace zero. The quotient by the negligible
morphisms is semisimple, and its simple objects are the classes of the objects without
non-trivial idempotents whose dimension is not zero; the class of such an object of dimension
zero is a zero object.

* `CategoryTheory.Semisimplification.map_eq_zero_iff`: a morphism between objects without
  non-trivial idempotents is killed exactly when it is not invertible or its source has
  dimension zero.
* `CategoryTheory.Semisimplification.isSemisimple`: semisimplicity of the quotient.
* `CategoryTheory.Semisimplification.simple_iff`: the simple objects of the quotient.
-/

universe w v u

namespace CategoryTheory

namespace Semisimplification

open MonoidalCategory PivotalCategoryB Limits

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]

variable (k) in
/-- The trace as a linear form on the endomorphisms of an object of an additive spherical
category. -/
noncomputable def traceForm (X : C) : (X ⟶ X) →ₗ[k] k where
  toFun f := scalarTrace k f
  map_add' f g := by
    have h : Function.Bijective (algebraMap k (End (𝟙_ C))) :=
      IsAdditiveSpherical.algebraMap_bijective
    simp only [scalarTrace]
    rw [leftTrace_add]
    exact TensorCat.endScalar_add h _ _
  map_smul' a f := by
    have h : Function.Bijective (algebraMap k (End (𝟙_ C))) :=
      IsAdditiveSpherical.algebraMap_bijective
    simp only [scalarTrace]
    rw [leftTrace_smul]
    exact TensorCat.endScalar_smul h _ _

/-- The trace form vanishes exactly on the endomorphisms of left trace zero. -/
theorem traceForm_eq_zero_iff {X : C} (f : X ⟶ X) : traceForm k X f = 0 ↔ leftTrace f = 0 :=
  TensorCat.endScalar_eq_zero_iff IsAdditiveSpherical.algebraMap_bijective _

/-- The class of a morphism vanishes exactly when all its trace pairings do. -/
theorem map_eq_zero_iff_forall {X Y : C} (f : X ⟶ Y) :
    (TensorIdeal.negligible k C).quotientFunctor.map f = 0 ↔
      ∀ g : Y ⟶ X, traceForm k X (f ≫ g) = 0 := by
  rw [TensorIdeal.quotientFunctor_map_eq_zero_iff,
    TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero]
  exact forall_congr' fun g => (traceForm_eq_zero_iff _).symm

variable [IsAlgClosed k]
  (hnil : ∀ (X : C) (ν : End X), IsNilpotent ν → leftTrace (ν : X ⟶ X) = 0)

include hnil

/-- The class of an object without non-trivial idempotents is a zero object exactly when its
dimension is zero. -/
theorem isZero_obj_iff {X : C} (hX₀ : 𝟙 X ≠ 0)
    (hX : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) :
    IsZero ((TensorIdeal.negligible k C).quotientFunctor.obj X) ↔ dim X = 0 := by
  have := IsAdditiveSpherical.finite_hom (k := k) X X
  rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id]
  refine (map_id_eq_zero_iff (k := k) (TensorIdeal.negligible k C).quotientFunctor (traceForm k)
    (fun X ν hν => (traceForm_eq_zero_iff _).2 (hnil X ν hν))
    map_eq_zero_iff_forall hX₀ hX).trans ?_
  exact traceForm_eq_zero_iff _

/-- A morphism between objects without non-trivial idempotents is negligible exactly when it is
not an isomorphism or its source has dimension zero. -/
theorem map_eq_zero_iff {X Y : C} (hX₀ : 𝟙 X ≠ 0)
    (hX : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X)
    (hY : ∀ e : Y ⟶ Y, e ≫ e = e → e = 0 ∨ e = 𝟙 Y) (f : X ⟶ Y) :
    (TensorIdeal.negligible k C).quotientFunctor.map f = 0 ↔ ¬ IsIso f ∨ dim X = 0 := by
  have := IsAdditiveSpherical.finite_hom (k := k) X X
  constructor
  · intro h
    by_cases hf : IsIso f
    · right
      refine (isZero_obj_iff (k := k) hnil hX₀ hX).1 ?_
      rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, ← IsIso.hom_inv_id f,
        Functor.map_comp, h, zero_comp]
    · exact Or.inl hf
  · rintro (h | h)
    · exact map_eq_zero_of_not_isIso (k := k) (TensorIdeal.negligible k C).quotientFunctor
        (traceForm k) (fun X ν hν => (traceForm_eq_zero_iff _).2 (hnil X ν hν))
        map_eq_zero_iff_forall hX₀ hX hY f h
    · exact ((isZero_obj_iff (k := k) hnil hX₀ hX).2 h).eq_of_src _ _

/-- Every endomorphism of the class of an object without non-trivial idempotents is a scalar. -/
theorem exists_eq_smul_id {X : C} (hX₀ : 𝟙 X ≠ 0)
    (hX : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X)
    (φ : (TensorIdeal.negligible k C).quotientFunctor.obj X ⟶
      (TensorIdeal.negligible k C).quotientFunctor.obj X) : ∃ c : k, φ = c • 𝟙 _ :=
  haveI := IsAdditiveSpherical.finite_hom (k := k) X X
  exists_eq_smul_id_map_obj (k := k) (TensorIdeal.negligible k C).quotientFunctor (traceForm k)
    (fun X ν hν => (traceForm_eq_zero_iff _).2 (hnil X ν hν))
    map_eq_zero_iff_forall (TensorIdeal.negligible k C).quotientFunctor_map_surjective hX₀ hX φ

omit hnil [IsAlgClosed k] in
variable (k) in
/-- The classes of the non-zero objects without non-trivial idempotents. -/
def IsIndecomposableClass (S : (TensorIdeal.negligible k C).Quotient) : Prop :=
  ∃ X : C, 𝟙 X ≠ 0 ∧ (∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) ∧
    (TensorIdeal.negligible k C).quotientFunctor.obj X = S

/-- A non-zero morphism between classes of objects without non-trivial idempotents is an
isomorphism. -/
theorem isIso_of_ne_zero {S T : (TensorIdeal.negligible k C).Quotient}
    (hS : IsIndecomposableClass k S) (hT : IsIndecomposableClass k T) (t : S ⟶ T)
    (ht : t ≠ 0) : IsIso t := by
  obtain ⟨X, hX₀, hX, rfl⟩ := hS
  obtain ⟨Y, _, hY, rfl⟩ := hT
  obtain ⟨f, rfl⟩ := (TensorIdeal.negligible k C).quotientFunctor_map_surjective X Y t
  have hf : IsIso f := by
    by_contra h
    exact ht ((map_eq_zero_iff hnil hX₀ hX hY f).2 (Or.inl h))
  infer_instance

omit hnil [IsAlgClosed k] in
/-- When idempotents split, every object of the quotient is a finite direct sum of classes of
objects without non-trivial idempotents. -/
theorem exists_bicone_isIndecomposableClass [IsIdempotentComplete C]
    (X : (TensorIdeal.negligible k C).Quotient) :
    ∃ (m : ℕ) (S : Fin m → (TensorIdeal.negligible k C).Quotient) (b : Bicone S),
      (∀ a, IsIndecomposableClass k (S a)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  obtain ⟨X, rfl⟩ := (TensorIdeal.negligible k C).quotientFunctor_obj_surjective X
  obtain ⟨α, _, S, ι, π, hS, h1, h2, h3⟩ := SemisimpleAbelian.exists_decomposition_of_finrank_le
    k _ X (IsAdditiveSpherical.finite_hom (k := k) X X) le_rfl
  let Q := (TensorIdeal.negligible k C).quotientFunctor
  obtain ⟨m, c, b, hb, hpt⟩ := SemisimpleAbelian.exists_bicone_of_decomposition
    (fun a => Q.obj (S a)) (fun a => Q.map (ι a)) (fun a => Q.map (π a))
    (fun a => by rw [← Functor.map_comp, h1, CategoryTheory.Functor.map_id])
    (fun a a' h => by rw [← Functor.map_comp, h2 a a' h, Functor.map_zero])
    (by
      simp only [← Functor.map_comp]
      rw [← Functor.map_sum, h3, CategoryTheory.Functor.map_id])
  exact ⟨m, fun j => Q.obj (S (c j)), b, fun j => ⟨S (c j), (hS (c j)).1, (hS (c j)).2, rfl⟩,
    hb, ⟨eqToIso hpt.symm⟩⟩

/-- The quotient by the negligible morphisms is semisimple. -/
theorem isSemisimple [IsIdempotentComplete C] :
    TensorCat.IsSemisimple (TensorIdeal.negligible k C).Quotient :=
  SemisimpleAbelian.isSemisimple_of_schur _ (IsIndecomposableClass k)
    (fun hS hT t ht => isIso_of_ne_zero hnil hS hT t ht) exists_bicone_isIndecomposableClass

/-- An object of the quotient is simple exactly when it is the class, up to isomorphism, of an
object without non-trivial idempotents of non-zero dimension. -/
theorem simple_iff [IsIdempotentComplete C] (S : (TensorIdeal.negligible k C).Quotient) :
    Simple S ↔ ∃ X : C, (∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) ∧ dim X ≠ 0 ∧
      Nonempty ((TensorIdeal.negligible k C).quotientFunctor.obj X ≅ S) := by
  constructor
  · intro hS
    obtain ⟨A, ⟨X, hX₀, hX, rfl⟩, ⟨φ⟩⟩ := SemisimpleAbelian.exists_iso_of_simple
      (IsIndecomposableClass k) (fun hS hT t ht => isIso_of_ne_zero hnil hS hT t ht)
      (SemisimpleAbelian.exists_cover_of_forall_bicone _ exists_bicone_isIndecomposableClass) S
    exact ⟨X, hX, fun h0 => Simple.not_isZero S
      (((isZero_obj_iff (k := k) hnil hX₀ hX).2 h0).of_iso φ.symm), ⟨φ⟩⟩
  · rintro ⟨X, hX, hd, ⟨φ⟩⟩
    have hX₀ : 𝟙 X ≠ 0 := fun h => hd (by rw [dim, h, leftTrace_zero])
    have := SemisimpleAbelian.simple_of_schur (IsIndecomposableClass k)
      (fun hS hT t ht => isIso_of_ne_zero hnil hS hT t ht)
      (SemisimpleAbelian.exists_cover_of_forall_bicone _ exists_bicone_isIndecomposableClass)
      ⟨X, hX₀, hX, rfl⟩ fun h0 => hd ((isZero_obj_iff (k := k) hnil hX₀ hX).1 h0)
    exact Simple.of_iso φ.symm

end Semisimplification

end CategoryTheory
