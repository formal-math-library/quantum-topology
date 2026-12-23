/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Semisimple.TraceClass
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The retracts of the direct sums of the image of a functor, and their trace

Let `Φ : D ⥤ C` be a functor to a preadditive category.  The class `Φ.sumRetracts` consists of
the retracts of the finite direct sums of objects `Φ.obj d`.  It is defined without direct sums:
an object `A` is in the class when its identity is a finite sum `∑ j, π j ≫ ι j` of morphisms
through objects `Φ.obj (d j)` (`CategoryTheory.Functor.SumRetractData`); when `C` has finite
direct sums this says that `A` is a retract of `⨁ j, Φ.obj (d j)`.

The class contains the objects `Φ.obj d` and is closed under isomorphisms, retracts and binary
direct sums; for a monoidal functor it contains the unit and is closed under tensor products.
If `Φ` is linear, full and faithful, and `D` has finite-dimensional spaces of morphisms and a
cyclic non-degenerate trace on its endomorphisms, then the spaces of morphisms of the class are
finite dimensional, the trace extends to the class (the sum of the traces of the diagonal
components of an endomorphism), cyclic and non-degenerate, and the class is a Schur class.

## Main definitions

* `CategoryTheory.Functor.SumRetractData Φ A`: a presentation of `A` as a retract of a finite
  direct sum of objects `Φ.obj d`.
* `CategoryTheory.Functor.sumRetracts Φ`: the class of the objects that have a presentation.
* `CategoryTheory.Functor.SumRetractData.trace`: the trace of a presentation.

## Main statements

* `CategoryTheory.Functor.sumRetracts_obj`, `sumRetracts_of_retract`, `sumRetracts_of_iso`,
  `sumRetracts_biprod`, `sumRetracts_unit`, `sumRetracts_tensor`: the closure properties.
* `CategoryTheory.Functor.finite_hom_of_sumRetracts`: finite-dimensional spaces of morphisms.
* `CategoryTheory.Functor.SumRetractData.trace_comp_comm`: the traces of two presentations are
  exchanged by a cyclic permutation, so the trace does not depend on the presentation.
* `CategoryTheory.Functor.exists_trace_sumRetracts`: the trace extends to the class.
* `CategoryTheory.Functor.isSchurClass_sumRetracts`: the class is a Schur class.
-/

open CategoryTheory Limits Module MonoidalCategory

universe v' u' v u

namespace CategoryTheory

namespace Functor

section Class

variable {D : Type u'} [Category.{v'} D] {C : Type u} [Category.{v} C] [Preadditive C]

/-- A presentation of the object `A` as a retract of a finite direct sum of objects `Φ.obj d`,
said without the direct sum: finitely many objects `d j`, morphisms `ι j : Φ.obj (d j) ⟶ A` and
`π j : A ⟶ Φ.obj (d j)`, and the identity of `A` is the sum of the `π j ≫ ι j`. -/
structure SumRetractData (Φ : D ⥤ C) (A : C) where
  /-- The index type of the summands. -/
  J : Type
  /-- The summands are finitely many. -/
  [fintype : Fintype J]
  /-- The objects whose images are the summands. -/
  d : J → D
  /-- The morphisms from the summands. -/
  ι : ∀ j, Φ.obj (d j) ⟶ A
  /-- The morphisms to the summands. -/
  π : ∀ j, A ⟶ Φ.obj (d j)
  /-- The identity is the sum of the morphisms through the summands. -/
  sum_π_ι : ∑ j, π j ≫ ι j = 𝟙 A

/-- The index type of the summands of a presentation is finite. -/
instance SumRetractData.instFintypeJ {Φ : D ⥤ C} {A : C} (F : Φ.SumRetractData A) :
    Fintype F.J :=
  F.fintype

/-- The retracts of the finite direct sums of the objects `Φ.obj d`: the objects whose identity
is a finite sum of morphisms that factor through objects `Φ.obj d`. -/
def sumRetracts (Φ : D ⥤ C) : ObjectProperty C := fun A => Nonempty (Φ.SumRetractData A)

variable (Φ : D ⥤ C)

/-- The presentation of `Φ.obj d` with one summand. -/
def SumRetractData.obj (d : D) : Φ.SumRetractData (Φ.obj d) where
  J := Unit
  d := fun _ => d
  ι := fun _ => 𝟙 _
  π := fun _ => 𝟙 _
  sum_π_ι := by simp

/-- The presentation of a retract of an object with a presentation. -/
def SumRetractData.ofRetract {A B : C} (r : Retract A B) (F : Φ.SumRetractData B) :
    Φ.SumRetractData A where
  J := F.J
  d := F.d
  ι := fun j => F.ι j ≫ r.r
  π := fun j => r.i ≫ F.π j
  sum_π_ι := by
    have h : ∑ j, (r.i ≫ F.π j) ≫ F.ι j ≫ r.r = r.i ≫ (∑ j, F.π j ≫ F.ι j) ≫ r.r := by
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    rw [h, F.sum_π_ι, Category.id_comp, r.retract]

/-- Every object `Φ.obj d` is a retract of a finite direct sum of such objects. -/
theorem sumRetracts_obj (d : D) : Φ.sumRetracts (Φ.obj d) :=
  ⟨SumRetractData.obj Φ d⟩

/-- A retract of a retract of a finite direct sum of objects `Φ.obj d` is one. -/
theorem sumRetracts_of_retract {A B : C} (r : Retract A B) (hB : Φ.sumRetracts B) :
    Φ.sumRetracts A :=
  hB.elim fun F => ⟨F.ofRetract Φ r⟩

/-- The class of the retracts of the finite direct sums of the objects `Φ.obj d` is closed under
isomorphisms. -/
theorem sumRetracts_of_iso {A B : C} (e : A ≅ B) (hA : Φ.sumRetracts A) : Φ.sumRetracts B :=
  Φ.sumRetracts_of_retract ⟨e.inv, e.hom, e.inv_hom_id⟩ hA

/-- The class of the retracts of the finite direct sums of the objects `Φ.obj d` is closed under
binary direct sums. -/
theorem sumRetracts_biprod [HasBinaryBiproducts C] {A B : C} (hA : Φ.sumRetracts A)
    (hB : Φ.sumRetracts B) : Φ.sumRetracts (A ⊞ B) := by
  obtain ⟨F⟩ := hA
  obtain ⟨G⟩ := hB
  refine ⟨⟨F.J ⊕ G.J, Sum.elim F.d G.d,
    fun s => match s with
      | Sum.inl j => F.ι j ≫ biprod.inl
      | Sum.inr l => G.ι l ≫ biprod.inr,
    fun s => match s with
      | Sum.inl j => biprod.fst ≫ F.π j
      | Sum.inr l => biprod.snd ≫ G.π l, ?_⟩⟩
  rw [Fintype.sum_sum_type]
  have h1 : ∑ j, ((biprod.fst : A ⊞ B ⟶ A) ≫ F.π j) ≫ F.ι j ≫ (biprod.inl : A ⟶ A ⊞ B) =
      (biprod.fst : A ⊞ B ⟶ A) ≫ (∑ j, F.π j ≫ F.ι j) ≫ (biprod.inl : A ⟶ A ⊞ B) := by
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  have h2 : ∑ l, ((biprod.snd : A ⊞ B ⟶ B) ≫ G.π l) ≫ G.ι l ≫ (biprod.inr : B ⟶ A ⊞ B) =
      (biprod.snd : A ⊞ B ⟶ B) ≫ (∑ l, G.π l ≫ G.ι l) ≫ (biprod.inr : B ⟶ A ⊞ B) := by
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  change (∑ j, ((biprod.fst : A ⊞ B ⟶ A) ≫ F.π j) ≫ F.ι j ≫ (biprod.inl : A ⟶ A ⊞ B)) +
    ∑ l, ((biprod.snd : A ⊞ B ⟶ B) ≫ G.π l) ≫ G.ι l ≫ (biprod.inr : B ⟶ A ⊞ B) = 𝟙 (A ⊞ B)
  rw [h1, h2, F.sum_π_ι, G.sum_π_ι, Category.id_comp, Category.id_comp, biprod.total]

/-- A morphism between two objects with presentations vanishes as soon as all its components
between the summands vanish. -/
theorem SumRetractData.eq_zero_of_forall_comp_eq_zero {A B : C} (F : Φ.SumRetractData A)
    (G : Φ.SumRetractData B) {f : A ⟶ B} (h : ∀ j l, F.ι j ≫ f ≫ G.π l = 0) : f = 0 := by
  have h1 : f = (∑ j, F.π j ≫ F.ι j) ≫ f ≫ ∑ l, G.π l ≫ G.ι l := by
    rw [F.sum_π_ι, G.sum_π_ι, Category.id_comp, Category.comp_id]
  rw [h1]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun j _ => ?_
  have h2 : F.π j ≫ F.ι j ≫ f ≫ G.π l ≫ G.ι l = F.π j ≫ (F.ι j ≫ f ≫ G.π l) ≫ G.ι l := by
    simp only [Category.assoc]
  rw [h2, h j l, Limits.zero_comp, Limits.comp_zero]

/-- A composite through an object with a presentation is the sum of the composites through the
summands. -/
theorem SumRetractData.comp_eq_sum {B : C} (G : Φ.SumRetractData B) {X Y : C} (u : X ⟶ B)
    (v : B ⟶ Y) : u ≫ v = ∑ l, (u ≫ G.π l) ≫ G.ι l ≫ v := by
  have h1 : ∑ l, (u ≫ G.π l) ≫ G.ι l ≫ v = u ≫ (∑ l, G.π l ≫ G.ι l) ≫ v := by
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  rw [h1, G.sum_π_ι, Category.id_comp]

end Class

section Monoidal

variable {D : Type u'} [Category.{v'} D] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory D] [MonoidalCategory C] (Φ : D ⥤ C) [Φ.Monoidal]

/-- The unit object is in the class of a monoidal functor. -/
theorem sumRetracts_unit : Φ.sumRetracts (𝟙_ C) :=
  Φ.sumRetracts_of_iso (Functor.Monoidal.εIso Φ).symm (Φ.sumRetracts_obj (𝟙_ D))

/-- The class of the retracts of the finite direct sums of the objects `Φ.obj d` of a monoidal
functor is closed under tensor products. -/
theorem sumRetracts_tensor [MonoidalPreadditive C] {A B : C} (hA : Φ.sumRetracts A)
    (hB : Φ.sumRetracts B) : Φ.sumRetracts (A ⊗ B) := by
  obtain ⟨F⟩ := hA
  obtain ⟨G⟩ := hB
  refine ⟨⟨F.J × G.J, fun p => F.d p.1 ⊗ G.d p.2,
    fun p => (Functor.Monoidal.μIso Φ (F.d p.1) (G.d p.2)).inv ≫ (F.ι p.1 ⊗ₘ G.ι p.2),
    fun p => (F.π p.1 ⊗ₘ G.π p.2) ≫ (Functor.Monoidal.μIso Φ (F.d p.1) (G.d p.2)).hom, ?_⟩⟩
  rw [Fintype.sum_prod_type]
  have h : ∀ (j : F.J) (l : G.J),
      ((F.π j ⊗ₘ G.π l) ≫ (Functor.Monoidal.μIso Φ (F.d j) (G.d l)).hom) ≫
        (Functor.Monoidal.μIso Φ (F.d j) (G.d l)).inv ≫ (F.ι j ⊗ₘ G.ι l) =
      (F.π j ≫ F.ι j) ⊗ₘ (G.π l ≫ G.ι l) := by
    intro j l
    rw [Category.assoc, Iso.hom_inv_id_assoc, MonoidalCategory.tensorHom_comp_tensorHom]
  simp only [h]
  have h' : ∑ j, ∑ l, (F.π j ≫ F.ι j) ⊗ₘ (G.π l ≫ G.ι l) =
      (∑ j, F.π j ≫ F.ι j) ⊗ₘ (∑ l, G.π l ≫ G.ι l) := by
    rw [CategoryTheory.sum_tensor]
    exact Finset.sum_congr rfl fun j _ => (CategoryTheory.tensor_sum _ _ _).symm
  rw [h', F.sum_π_ι, G.sum_π_ι, MonoidalCategory.id_tensorHom_id]

end Monoidal

section Trace

variable {k : Type*} [Field k] {D : Type u'} [Category.{v'} D] [Preadditive D]
  [CategoryTheory.Linear k D] {C : Type u} [Category.{v} C] [Preadditive C]
  [CategoryTheory.Linear k C] (Φ : D ⥤ C) [Φ.Additive] [Φ.Linear k] [Φ.Full]

/-- Between two retracts of finite direct sums of objects `Φ.obj d` the morphisms form a
finite-dimensional space, when those of the source category do and `Φ` is full. -/
theorem finite_hom_of_sumRetracts (hfin : ∀ X Y : D, Module.Finite k (X ⟶ Y)) {A B : C}
    (hA : Φ.sumRetracts A) (hB : Φ.sumRetracts B) : Module.Finite k (A ⟶ B) := by
  obtain ⟨F⟩ := hA
  obtain ⟨G⟩ := hB
  have hfinC : ∀ X Y : D, Module.Finite k (Φ.obj X ⟶ Φ.obj Y) := fun X Y =>
    haveI := hfin X Y
    Module.Finite.of_surjective (Φ.mapLinearMap k) Φ.map_surjective
  let comp : (A ⟶ B) →ₗ[k] ∀ (j : F.J) (l : G.J), (Φ.obj (F.d j) ⟶ Φ.obj (G.d l)) :=
    LinearMap.pi fun j => LinearMap.pi fun l =>
      (CategoryTheory.Linear.leftComp k _ (F.ι j)) ∘ₗ (CategoryTheory.Linear.rightComp k _ (G.π l))
  have hinj : Function.Injective comp := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    refine F.eq_zero_of_forall_comp_eq_zero Φ G fun j l => ?_
    exact congrFun (congrFun hf j) l
  exact Module.Finite.of_injective comp hinj

variable [Φ.Faithful]

/-- The inverse of a full and faithful linear functor on morphisms, as a linear map. -/
noncomputable def preimageLinearMap (X Y : D) : (Φ.obj X ⟶ Φ.obj Y) →ₗ[k] (X ⟶ Y) where
  toFun := Φ.preimage
  map_add' f g := Φ.map_injective (by simp)
  map_smul' c f := Φ.map_injective (by simp)

/-- The trace of a presentation: the sum over the summands of the traces of the diagonal
components of an endomorphism, read in the source category. -/
noncomputable def SumRetractData.trace {A : C} (F : Φ.SumRetractData A)
    (tr : ∀ X : D, (X ⟶ X) →ₗ[k] k) : (A ⟶ A) →ₗ[k] k :=
  ∑ j, tr (F.d j) ∘ₗ Φ.preimageLinearMap (k := k) (F.d j) (F.d j) ∘ₗ
    CategoryTheory.Linear.leftComp k _ (F.ι j) ∘ₗ CategoryTheory.Linear.rightComp k _ (F.π j)

/-- The trace of a presentation, on an endomorphism. -/
theorem SumRetractData.trace_apply {A : C} (F : Φ.SumRetractData A)
    (tr : ∀ X : D, (X ⟶ X) →ₗ[k] k) (f : A ⟶ A) :
    F.trace Φ tr f = ∑ j, tr (F.d j) (Φ.preimage (F.ι j ≫ f ≫ F.π j)) := by
  simp [SumRetractData.trace, preimageLinearMap]

/-- The trace of the presentation of `Φ.obj X` with one summand is the trace of the source
category. -/
theorem SumRetractData.trace_obj (tr : ∀ X : D, (X ⟶ X) →ₗ[k] k) (X : D)
    (f : Φ.obj X ⟶ Φ.obj X) :
    (SumRetractData.obj Φ X).trace Φ tr f = tr X (Φ.preimage f) := by
  rw [SumRetractData.trace_apply]
  change ∑ _j : Unit, tr X (Φ.preimage (𝟙 _ ≫ f ≫ 𝟙 _)) = _
  simp

/-- The traces of two presentations are exchanged by a cyclic permutation: for a cyclic trace on
the source category, the trace of `f ≫ g` for a presentation of `A` is the trace of `g ≫ f` for
a presentation of `B`.  In particular the trace of an object does not depend on the
presentation. -/
theorem SumRetractData.trace_comp_comm {A B : C} (F : Φ.SumRetractData A)
    (G : Φ.SumRetractData B) (tr : ∀ X : D, (X ⟶ X) →ₗ[k] k)
    (htr : ∀ (X Y : D) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
    (f : A ⟶ B) (g : B ⟶ A) : F.trace Φ tr (f ≫ g) = G.trace Φ tr (g ≫ f) := by
  have key : ∀ {A B : C} (F : Φ.SumRetractData A) (G : Φ.SumRetractData B) (f : A ⟶ B)
      (g : B ⟶ A), F.trace Φ tr (f ≫ g) = ∑ j, ∑ l,
        tr (F.d j) (Φ.preimage (F.ι j ≫ f ≫ G.π l) ≫ Φ.preimage (G.ι l ≫ g ≫ F.π j)) := by
    intro A B F G f g
    rw [SumRetractData.trace_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : F.ι j ≫ (f ≫ g) ≫ F.π j =
        ∑ l, (F.ι j ≫ f ≫ G.π l) ≫ G.ι l ≫ g ≫ F.π j := by
      simpa only [Category.assoc] using G.comp_eq_sum Φ (F.ι j ≫ f) (g ≫ F.π j)
    have h2 : Φ.preimage (F.ι j ≫ (f ≫ g) ≫ F.π j) =
        ∑ l, Φ.preimage (F.ι j ≫ f ≫ G.π l) ≫ Φ.preimage (G.ι l ≫ g ≫ F.π j) := by
      apply Φ.map_injective
      rw [Φ.map_preimage, h1, Functor.map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Functor.map_comp, Φ.map_preimage, Φ.map_preimage]
    rw [h2, _root_.map_sum]
  rw [key F G f g, key G F g f, Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => htr _ _ _ _

/-- The trace of a presentation is non-degenerate when the trace of the source category is
cyclic and non-degenerate: for a non-zero morphism `f : A ⟶ B` between objects with
presentations there is `g : B ⟶ A` such that `f ≫ g` has non-zero trace. -/
theorem SumRetractData.exists_trace_comp_ne_zero {A B : C} (F : Φ.SumRetractData A)
    (G : Φ.SumRetractData B) (tr : ∀ X : D, (X ⟶ X) →ₗ[k] k)
    (htr : ∀ (X Y : D) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
    (hnd : ∀ (X Y : D) (f : X ⟶ Y), f ≠ 0 → ∃ g : Y ⟶ X, tr X (f ≫ g) ≠ 0)
    (f : A ⟶ B) (hf : f ≠ 0) : ∃ g : B ⟶ A, F.trace Φ tr (f ≫ g) ≠ 0 := by
  obtain ⟨j, l, hjl⟩ : ∃ j l, F.ι j ≫ f ≫ G.π l ≠ 0 := by
    by_contra hcon
    refine hf (F.eq_zero_of_forall_comp_eq_zero Φ G fun j l => ?_)
    by_contra h0
    exact hcon ⟨j, l, h0⟩
  have hu : Φ.preimage (F.ι j ≫ f ≫ G.π l) ≠ 0 := by
    intro h0
    apply hjl
    rw [← Φ.map_preimage (F.ι j ≫ f ≫ G.π l), h0, Functor.map_zero]
  obtain ⟨v, hv⟩ := hnd _ _ _ hu
  refine ⟨G.π l ≫ Φ.map v ≫ F.ι j, ?_⟩
  have h1 : f ≫ G.π l ≫ Φ.map v ≫ F.ι j = (f ≫ G.π l ≫ Φ.map v) ≫ F.ι j := by
    simp only [Category.assoc]
  rw [h1, F.trace_comp_comm Φ (SumRetractData.obj Φ (F.d j)) tr htr, SumRetractData.trace_obj]
  have h2 : Φ.preimage (F.ι j ≫ f ≫ G.π l ≫ Φ.map v) =
      Φ.preimage (F.ι j ≫ f ≫ G.π l) ≫ v := by
    apply Φ.map_injective
    rw [Φ.map_preimage, Functor.map_comp, Φ.map_preimage]
    simp only [Category.assoc]
  rw [h2]
  exact hv

/-- The trace of the source category of a full and faithful linear functor `Φ` extends to the
retracts of the finite direct sums of the objects `Φ.obj d`: there is a family of linear forms
on the endomorphisms of the objects of the target category which restricts to the given trace
on the objects `Φ.obj X` and is cyclic and non-degenerate on the class, when the given trace is
cyclic and non-degenerate. -/
theorem exists_trace_sumRetracts (tr : ∀ X : D, (X ⟶ X) →ₗ[k] k)
    (htr : ∀ (X Y : D) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
    (hnd : ∀ (X Y : D) (f : X ⟶ Y), f ≠ 0 → ∃ g : Y ⟶ X, tr X (f ≫ g) ≠ 0) :
    ∃ T : ∀ A : C, (A ⟶ A) →ₗ[k] k, (∀ (X : D) (f : X ⟶ X), T (Φ.obj X) (Φ.map f) = tr X f) ∧
      (∀ {A B : C}, Φ.sumRetracts A → Φ.sumRetracts B → ∀ (f : A ⟶ B) (g : B ⟶ A),
        T A (f ≫ g) = T B (g ≫ f)) ∧
      ∀ {A B : C}, Φ.sumRetracts A → Φ.sumRetracts B → ∀ f : A ⟶ B, f ≠ 0 →
        ∃ g : B ⟶ A, T A (f ≫ g) ≠ 0 := by
  classical
  let T : ∀ A : C, (A ⟶ A) →ₗ[k] k := fun A =>
    if h : Φ.sumRetracts A then (Classical.choice h).trace Φ tr else 0
  have hT : ∀ {A : C} (hA : Φ.sumRetracts A), T A = (Classical.choice hA).trace Φ tr :=
    fun hA => dif_pos hA
  refine ⟨T, fun X f => ?_, fun {A B} hA hB f g => ?_, fun {A B} hA hB f hf => ?_⟩
  · rw [hT (Φ.sumRetracts_obj X), ← Category.comp_id (Φ.map f),
      SumRetractData.trace_comp_comm Φ _ (SumRetractData.obj Φ X) tr htr,
      SumRetractData.trace_obj, Category.id_comp, Φ.preimage_map]
  · rw [hT hA, hT hB]
    exact SumRetractData.trace_comp_comm Φ _ _ tr htr f g
  · rw [hT hA]
    exact SumRetractData.exists_trace_comp_ne_zero Φ _ (Classical.choice hB) tr htr hnd f hf

/-- For an additive linear full faithful functor `Φ` from a category with finite-dimensional
spaces of morphisms and a cyclic non-degenerate trace on its endomorphisms, the retracts of the
finite direct sums of the objects `Φ.obj d` form a Schur class: the trace extends to them (sum
over the summands) and stays non-degenerate. -/
theorem isSchurClass_sumRetracts [HasBinaryBiproducts C] [IsIdempotentComplete C]
    (hfin : ∀ X Y : D, Module.Finite k (X ⟶ Y)) (tr : ∀ X : D, (X ⟶ X) →ₗ[k] k)
    (htr : ∀ (X Y : D) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
    (hnd : ∀ (X Y : D) (f : X ⟶ Y), f ≠ 0 → ∃ g : Y ⟶ X, tr X (f ≫ g) ≠ 0) :
    Φ.sumRetracts.IsSchurClass k := by
  obtain ⟨T, -, -, hT⟩ := Φ.exists_trace_sumRetracts tr htr hnd
  exact ObjectProperty.isSchurClass_of_trace Φ.sumRetracts
    (fun e hA => Φ.sumRetracts_of_iso e hA) (fun hA hB => Φ.sumRetracts_biprod hA hB)
    (fun r hB => Φ.sumRetracts_of_retract r hB)
    (fun hA hB => Φ.finite_hom_of_sumRetracts hfin hA hB) T hT

end Trace

end Functor

end CategoryTheory
