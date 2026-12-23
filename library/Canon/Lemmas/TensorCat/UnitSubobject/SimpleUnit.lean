/-
Sums and matrices indexed by the simple objects that a simple subobject of a simple unit
object preserves.
-/
import Canon.Lemmas.Matrix.KroneckerNondegenerate
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.Lemmas.TensorCat.SplittingFamily
import Canon.Lemmas.TensorCat.UnitSubobject
import Canon.TensorCat.Modular

/-!
# Simple subobjects of a simple unit object

Let the unit object of a braided monoidal linear category with duals be simple, and let `S` be
a subobject of the unit object whose underlying object is simple; so `S` is the whole unit
object.  Let `P` be the set of the classes `i` of simple objects with `S ⊗ X ≅ X` for the
chosen representative `X` of `i`: it contains every class.

* `TensorCat.unitSubobject_finsum_mem_eq`: a sum over `P` of a function of the twist and of the
  scalar by which the dimension acts on `S` is the sum over all classes of that function of the
  twist and the dimension.
* `TensorCat.unitSubobject_nondegenerate_iff`: the matrix indexed by `P` of the scalars by
  which the traces of the double braidings act on `S` is non-degenerate exactly when the
  S-matrix is.
* `TensorCat.unitSubobject_forall_iff_isModular`: a multifusion category with a ribbon
  structure in which every such `S` has the scalars as endomorphisms and a non-degenerate
  matrix is a modular category, and conversely.

These statements name no notion built on subobjects of the unit object: the set `P`, the
scalars and the matrix are arguments, with their defining properties as hypotheses.
-/

universe w v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

open Classical in
/-- With a simple unit object, let `S` be a subobject of the unit object with simple underlying
object, `P` the set of the classes of simple objects that `S` preserves, and `d i` the scalar
by which the dimension of the class `i` acts on `S`.  A sum over `P` of a function `F` of the
twist and of `d` is the sum over all classes of `F` of the twist and the dimension. -/
theorem unitSubobject_finsum_mem_eq [Simple (𝟙_ C)] {M : Type*} [AddCommMonoid M]
    (S : Subobject (𝟙_ C)) [Simple (S : C)] (θ : 𝟭 C ≅ 𝟭 C) (F : k → k → M)
    (P : Set (SimpleClass C)) (hP : ∀ i, i ∈ P ↔ Nonempty ((S : C) ⊗ i.out ≅ i.out))
    (d : SimpleClass C → k)
    (hd : ∀ i, d i =
      if h : ∃ a : k, S.arrow ≫ ribbonDim θ i.out = a • S.arrow then h.choose else 0) :
    ∑ᶠ i ∈ P, F (twistScalar k θ i.out) (d i) =
      ∑ᶠ i : SimpleClass C, F (twistScalar k θ i.out) (ribbonScalarDim k θ i.out) := by
  have := subobject_isIso_arrow S
  have hu : P = Set.univ :=
    Set.eq_univ_of_forall fun i => (hP i).2 (unitSubobject_nonempty_tensor_iso S i.out)
  rw [hu, finsum_mem_univ]
  refine finsum_congr fun i => ?_
  rw [hd i, unitSubobject_dite_choose_eq_endScalar k S]
  rfl

open Classical in
/-- With a simple unit object, let `S` be a subobject of the unit object with simple underlying
object, `P` the set of the classes of simple objects that `S` preserves, and `N` the matrix
indexed by `P` of the scalars by which the traces of the double braidings act on `S`.  Then
`P` is finite with `N` non-degenerate exactly when there are finitely many classes of simple
objects and the S-matrix is non-degenerate. -/
theorem unitSubobject_nondegenerate_iff [Simple (𝟙_ C)] (S : Subobject (𝟙_ C))
    [Simple (S : C)] (θ : 𝟭 C ≅ 𝟭 C) (P : Set (SimpleClass C))
    (hP : ∀ i, i ∈ P ↔ Nonempty ((S : C) ⊗ i.out ≅ i.out)) (N : Matrix P P k)
    (hN : ∀ i j : P, N i j =
      if h : ∃ a : k, S.arrow ≫ sPairing θ i.1.out j.1.out = a • S.arrow then h.choose else 0) :
    (∃ _ : Finite P, N.Nondegenerate) ↔
      ∃ _ : Finite (SimpleClass C), (sMatrix k θ).Nondegenerate := by
  have := subobject_isIso_arrow S
  have hu : P = Set.univ :=
    Set.eq_univ_of_forall fun i => (hP i).2 (unitSubobject_nonempty_tensor_iso S i.out)
  let e : P ≃ SimpleClass C := (Equiv.setCongr hu).trans (Equiv.Set.univ (SimpleClass C))
  have he : ∀ i : P, e i = i.1 := fun i => rfl
  have hM : N = (sMatrix k θ).submatrix e e := by
    ext i j
    rw [Matrix.submatrix_apply, he, he, hN, unitSubobject_dite_choose_eq_endScalar k S]
    rfl
  constructor
  · rintro ⟨hfin, hnd⟩
    have hfin' : Finite (SimpleClass C) := Finite.of_equiv _ e
    refine ⟨hfin', ?_⟩
    rw [hM] at hnd
    exact (Matrix.nondegenerate_submatrix_equiv_iff e _).1 hnd
  · rintro ⟨hfin, hnd⟩
    have hfin' : Finite P := Finite.of_equiv _ e.symm
    refine ⟨hfin', ?_⟩
    rw [hM]
    exact (Matrix.nondegenerate_submatrix_equiv_iff e _).2 hnd

/-- With a simple unit object, a multifusion category with a ribbon structure `θ` is a modular
category exactly when every subobject of the unit object with simple underlying object has
the scalars as its only endomorphisms and satisfies a condition `Q` that, for each such
subobject, is equivalent to the non-degeneracy of the S-matrix. -/
theorem unitSubobject_forall_iff_isModular [Simple (𝟙_ C)] (θ : 𝟭 C ≅ 𝟭 C)
    (Q : Subobject (𝟙_ C) → Prop)
    (hQ : ∀ S : Subobject (𝟙_ C), Simple (S : C) →
      (Q S ↔ ∃ _ : Finite (SimpleClass C), (sMatrix k θ).Nondegenerate)) :
    (IsMultifusion k C ∧ IsRibbon θ ∧ ∀ S : Subobject (𝟙_ C), Simple (S : C) →
      Function.Bijective (algebraMap k (End (S : C))) ∧ Q S) ↔ IsModular k θ := by
  have hs : Simple (Subobject.mk (𝟙 (𝟙_ C)) : C) := simple_subobject_mk _
  constructor
  · rintro ⟨hmf, hr, h⟩
    obtain ⟨hb, hq⟩ := h _ hs
    have hfus : IsFusion k C :=
      { hmf with
        unit_end := bijective_algebraMap_end_of_iso hb (Subobject.underlyingIso (𝟙 (𝟙_ C))) }
    exact ⟨⟨hfus, hr⟩, (hQ _ hs).1 hq⟩
  · rintro ⟨⟨hfus, hr⟩, hnd⟩
    refine ⟨hfus.toIsMultifusion, hr, fun S hS => ⟨?_, (hQ S hS).2 hnd⟩⟩
    have := subobject_isIso_arrow S
    exact bijective_algebraMap_end_of_iso hfus.unit_end (asIso S.arrow).symm

end TensorCat
