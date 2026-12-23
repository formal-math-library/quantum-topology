/-
Finite semisimple categories, regular morphisms and linear functors given on simple objects.
-/
import Canon.Lemmas.Semisimple.DecompositionFunctor
import Canon.Lemmas.Semisimple.FiniteSemisimpleOfFamily
import Canon.Lemmas.Semisimple.SimpleRepresentatives
import Canon.Lemmas.SemisimpleAbelian.Indecomposable

/-!
# Finite semisimple categories by their regular morphisms

Over an algebraically closed field every morphism `f` of a finite semisimple category is
regular, `f ≫ g ≫ f = f` for some `g`; conversely, a linear category with finite biproducts,
split idempotents and finite-dimensional spaces of morphisms is finite semisimple when its
morphisms are regular and finitely many objects map non-trivially to every non-zero object.

## Main results

* `CategoryTheory.IsFiniteSemisimpleCategory.exists_regular`: morphisms are regular.
* `CategoryTheory.isFiniteSemisimpleCategory_of_regular`: the converse.
* `CategoryTheory.Semisimple.exists_linearFunctor_of_family`: a linear functor with any
  prescribed values at a complete family of split simple objects.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple TensorCat

universe w v u u₂

namespace CategoryTheory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- Over an algebraically closed field every morphism of a finite semisimple category is
regular. -/
theorem IsFiniteSemisimpleCategory.exists_regular [IsAlgClosed k]
    [IsFiniteSemisimpleCategory C k] {A B : C} (f : A ⟶ B) : ∃ g : B ⟶ A, f ≫ g ≫ f = f := by
  obtain ⟨I, _, X, o, -, hs, hd⟩ :=
    IsFiniteSemisimpleCategory.exists_homOrthogonal_family (C := C) k
  refine SemisimpleAbelian.exists_regular_of_schur (fun S => ∃ i, S = X i) ?_ (fun Z => ?_) f
  · rintro S T ⟨i, rfl⟩ ⟨j, rfl⟩ t ht
    obtain rfl : i = j := by
      by_contra h
      exact ht (o.eq_zero h t)
    exact (SemisimpleAbelian.eq_zero_or_isIso_of_scalar k (hs i) t).resolve_left ht
  · obtain ⟨D⟩ := hd Z
    exact ⟨D.n, fun a => X (D.idx a), D.ι, D.π, fun a => ⟨_, rfl⟩, D.total⟩

/-- A linear category over an algebraically closed field with finite biproducts, split
idempotents, finite-dimensional spaces of morphisms and regular morphisms is finite semisimple
when each of its non-zero objects receives a non-zero morphism from one of finitely many
objects. -/
theorem isFiniteSemisimpleCategory_of_regular [IsAlgClosed k] [HasFiniteBiproducts C]
    [IsIdempotentComplete C] (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f)
    (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) {J : Type*} [Finite J] (G : J → C)
    (hG : ∀ A : C, 𝟙 A ≠ 0 → ∃ (j : J) (f : G j ⟶ A), f ≠ 0) :
    IsFiniteSemisimpleCategory C k := by
  let P : C → Prop := fun S => 𝟙 S ≠ 0 ∧ ∀ f : S ⟶ S, ∃ c : k, f = c • 𝟙 S
  have schur : ∀ {S T : C}, P S → P T → ∀ t : S ⟶ T, t ≠ 0 → IsIso t := fun hS hT t ht =>
    SemisimpleAbelian.isIso_of_regular_of_scalar k hreg hS.2 hT.2 t ht
  have hdec : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C) (ι : ∀ a, S a ⟶ X) (π : ∀ a, X ⟶ S a),
      (∀ a, P (S a)) ∧ ∑ a, π a ≫ ι a = 𝟙 X := fun X => by
    obtain ⟨n, S, ι, π, hsc, hne, -, -, hsum⟩ :=
      SemisimpleAbelian.exists_split_decomposition_of_regular k hreg X (hfin X X)
    exact ⟨n, S, ι, π, fun a => ⟨hne a, hsc a⟩, hsum⟩
  have hP : ∀ {S T : C}, (S ≅ T) → P S → P T := fun {S T} e hS => ⟨fun h => hS.1 (by
      have h' := congrArg (fun t => e.hom ≫ t ≫ e.inv) h
      simpa using h'), fun f => by
    obtain ⟨c, hc⟩ := hS.2 (e.hom ≫ f ≫ e.inv)
    exact ⟨c, by simpa using congrArg (fun t => e.inv ≫ t ≫ e.hom) hc⟩⟩
  obtain ⟨m, R, hR⟩ := SemisimpleAbelian.exists_list_of_generators P schur hdec G
    fun A _ hA => hG A hA
  let I : Type u := {x : Quotient (isIsomorphicSetoid C) // P x.out}
  have hR' : ∀ x : I, ∃ j, Nonempty (x.1.out ≅ R j) := fun x =>
    (hR _ x.2).resolve_left fun h => x.2.1 ((IsZero.iff_id_eq_zero _).1 h)
  have hI : Finite I := by
    choose j hj using hR'
    refine Finite.of_injective j fun x y hxy => Subtype.ext ?_
    rw [← Quotient.out_eq x.1, ← Quotient.out_eq y.1]
    exact Quotient.sound ⟨(hj x).some ≪≫ eqToIso (congrArg R hxy) ≪≫ (hj y).some.symm⟩
  have o : HomOrthogonal (fun x : I => x.1.out) := fun x y hxy => by
    refine ⟨fun f g => ?_⟩
    have h : ∀ f : x.1.out ⟶ y.1.out, f = 0 := fun f => by
      by_contra hf
      have := schur x.2 y.2 f hf
      refine hxy (Subtype.ext ?_)
      rw [← Quotient.out_eq x.1, ← Quotient.out_eq y.1]
      exact Quotient.sound ⟨asIso f⟩
    rw [h f, h g]
  refine isFiniteSemisimpleCategory_of_family hfin o (fun x => x.2.1) (fun x => x.2.2) fun A => ?_
  obtain ⟨n, S, ι, π, hS, hsum⟩ := hdec A
  let e : ∀ a, (⟦S a⟧ : Quotient (isIsomorphicSetoid C)).out ≅ S a := fun a =>
    (Quotient.mk_out (s := isIsomorphicSetoid C) (S a)).some
  refine Decomposition.nonempty_of_sum_comp_eq_id o (fun x => x.2.2)
    (fun a => (⟨⟦S a⟧, hP (e a).symm (hS a)⟩ : I)) (fun a => π a ≫ (e a).inv)
    (fun a => (e a).hom ≫ ι a) ?_
  simpa using hsum

namespace Semisimple

variable {k} {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]

/-- An object whose endomorphisms are the scalars, and are not all zero, has endomorphism
algebra `k`. -/
theorem bijective_algebraMap_end {S : C} (h0 : 𝟙 S ≠ 0)
    (hs : ∀ f : S ⟶ S, ∃ c : k, f = c • 𝟙 S) : Function.Bijective (algebraMap k (End S)) := by
  refine ⟨fun a b hab => ?_, fun f => ?_⟩
  · rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at hab
    exact smul_id_injective k h0 hab
  · obtain ⟨c, hc⟩ := hs f
    exact ⟨c, (Algebra.algebraMap_eq_smul_one c).trans hc.symm⟩

attribute [local instance] matCompletionLinear in
/-- A linear functor takes any prescribed values, up to isomorphism, on a Hom-orthogonal family
of non-zero objects with scalar endomorphisms of which every object is a finite direct sum. -/
theorem exists_linearFunctor_of_family [HasFiniteBiproducts D] {I : Type*} {X : I → C}
    (oX : HomOrthogonal X) (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (dX : ∀ Z : C, Nonempty (Decomposition X Z)) (Y : I → D) :
    ∃ (F : C ⥤ D) (_ : F.Additive), F.Linear k ∧ ∀ i, Nonempty (F.obj (X i) ≅ Y i) := by
  have hX := fun i => bijective_algebraMap_end (h0 i) (hs i)
  let e : ∀ Z : C, Decomposition X Z := fun Z => (dX Z).some
  refine ⟨decompositionFunctor e ⋙ matLift (familyFunctor oX hX Y), inferInstance, inferInstance,
    fun i => ⟨?_⟩⟩
  exact (matLift (familyFunctor oX hX Y)).mapIso (e (X i)).matObjIsoEmbedding ≪≫
    (embeddingMatLiftIso (familyFunctor oX hX Y)).app i

end Semisimple

end CategoryTheory
