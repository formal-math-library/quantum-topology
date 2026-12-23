/-
General lemmas on objects of finite length and on semisimple objects.
-/
import Canon.Lemmas.TensorCat.ProjectiveCover
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SimpleBicone
import Canon.TensorCat.Basic

/-!
# Objects of finite length and semisimple objects: first properties

Lemmas about `TensorCat.HasFiniteLength` and `TensorCat.IsSemisimpleObject` that hold in any
category with zero morphisms, or in any preadditive category:

* both properties are invariant under isomorphism;
* zero objects and simple objects are semisimple, and simple objects have finite length;
* a direct sum of finitely many simple objects has finite length (the partial sums of the
  decomposition form a Jordan–Hölder series), so every semisimple object has finite length;
* in an abelian category, subobjects, quotients and extensions of objects of finite length
  have finite length (`TensorCat.HasFiniteLength.of_mono`, `TensorCat.HasFiniteLength.of_epi`,
  `TensorCat.hasFiniteLength_iff_of_shortExact`), and the length and the multiplicities of
  simple objects in a Jordan–Hölder series are well defined
  (`TensorCat.hasFiniteLength_iff_exists_compositionValue` and the Jordan–Hölder theorem
  `TensorCat.CompositionValue.unique`);
* in an abelian category, an object has finite length exactly when it is Artinian and
  Noetherian (`TensorCat.hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject`);
* in a finite abelian category every object has a projective cover
  (`TensorCat.IsFiniteAbelian.exists_projectiveCover`).
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u

section ZeroMorphisms

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- Having finite length is invariant under isomorphism. -/
theorem HasFiniteLength.of_iso {X Y : C} (e : X ≅ Y) (h : HasFiniteLength X) :
    HasFiniteLength Y := by
  induction h generalizing Y with
  | zero X hX => exact HasFiniteLength.zero Y (hX.of_iso e.symm)
  | @step X' Y' Z i p w hi hp hX hZ ih =>
    refine HasFiniteLength.step (i ≫ e.hom) (e.inv ≫ p) (by simp [w]) (mono_comp i e.hom) ?_
      hX hZ
    obtain ⟨hp⟩ := hp
    refine ⟨CokernelCofork.IsColimit.ofπ _ _
      (fun {W} g hg => hp.desc (CokernelCofork.ofπ (e.hom ≫ g) (by
        have : (i ≫ e.hom) ≫ g = 0 := hg
        simpa using this))) ?_ ?_⟩
    · intro W g hg
      have := hp.fac (CokernelCofork.ofπ (e.hom ≫ g) (by
        have : (i ≫ e.hom) ≫ g = 0 := hg
        simpa using this)) WalkingParallelPair.one
      simp only [Cofork.ofπ_pt, Cofork.ofπ_ι_app, Category.assoc] at this ⊢
      rw [this]; simp
    · intro W g hg m hm
      apply Cofork.IsColimit.hom_ext hp
      have h1 := hp.fac (CokernelCofork.ofπ (e.hom ≫ g) (by
        have : (i ≫ e.hom) ≫ g = 0 := hg
        simpa using this)) WalkingParallelPair.one
      simp only [Cofork.ofπ_pt, Cofork.ofπ_ι_app] at h1
      simp only [Cofork.π_ofπ]
      rw [h1, ← hm]; simp

open ZeroObject in
/-- A simple object has finite length, provided the category has a zero object: the
series is `0 ⊂ X`. -/
theorem HasFiniteLength.of_simple [HasZeroObject C] (X : C) [Simple X] : HasFiniteLength X := by
  refine HasFiniteLength.step (0 : (0 : C) ⟶ X) (𝟙 X) (by simp) inferInstance ?_
    (HasFiniteLength.zero _ (isZero_zero C)) inferInstance
  exact ⟨CokernelCofork.IsColimit.ofId _ rfl⟩

/-- A zero object is semisimple: it is the empty direct sum. -/
theorem IsSemisimpleObject.of_isZero {X : C} (h : IsZero X) : IsSemisimpleObject X :=
  .of_bicone (exists_bicone_simple_of_isZero h)

end ZeroMorphisms

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A simple object is semisimple: it is a direct sum with one summand. -/
theorem IsSemisimpleObject.of_simple (X : C) [Simple X] : IsSemisimpleObject X :=
  .of_bicone (exists_bicone_simple_of_simple X)

/-- In a preadditive category with finite biproducts, a direct sum of finitely many simple
objects has finite length: the partial sums of the decomposition form a Jordan–Hölder
series. -/
theorem hasFiniteLength_of_exists_bicone_simple [HasFiniteBiproducts C] {X : C}
    (h : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) :
    HasFiniteLength X :=
  induction_simple_extension_of_exists_bicone HasFiniteLength.zero HasFiniteLength.step h

/-- In a preadditive category with finite biproducts a semisimple object has finite length. -/
theorem IsSemisimpleObject.hasFiniteLength [HasFiniteBiproducts C] {X : C}
    (h : IsSemisimpleObject X) : HasFiniteLength X :=
  hasFiniteLength_of_exists_bicone_simple h.exists_bicone

end Preadditive

section Abelian

variable {C : Type u} [Category.{v} C]

/-- An object has finite length exactly when it has a Jordan–Hölder series in the sense of
`TensorCat.CompositionValue`, whatever the weight `φ`: the two inductive definitions have
the same steps. -/
theorem hasFiniteLength_iff_exists_compositionValue [HasZeroMorphisms C] {A : Type w}
    [AddCommMonoid A] (φ : C → A) (X : C) :
    HasFiniteLength X ↔ ∃ a : A, CompositionValue φ X a := by
  constructor
  · intro h
    induction h with
    | zero X hX => exact ⟨0, CompositionValue.zero X hX⟩
    | step i p w hi hp _ hZ ih =>
      obtain ⟨a, ha⟩ := ih
      exact ⟨_, CompositionValue.step i p w hi hp ha hZ⟩
  · rintro ⟨a, ha⟩
    exact ha.induction HasFiniteLength.zero HasFiniteLength.step

variable [Abelian C]

/-- In an abelian category, a subobject of an object of finite length has finite length. -/
theorem HasFiniteLength.of_mono {X Y : C} (f : X ⟶ Y) [Mono f] (h : HasFiniteLength Y) :
    HasFiniteLength X := by
  obtain ⟨n, hn⟩ := (hasFiniteLength_iff_exists_compositionValue (fun _ : C => (1 : ℕ)) Y).1 h
  exact (hasFiniteLength_iff_exists_compositionValue _ X).2 (hn.exists_of_mono f)

/-- In an abelian category, a quotient of an object of finite length has finite length. -/
theorem HasFiniteLength.of_epi {X Y : C} (f : X ⟶ Y) [Epi f] (h : HasFiniteLength X) :
    HasFiniteLength Y := by
  obtain ⟨n, hn⟩ := (hasFiniteLength_iff_exists_compositionValue (fun _ : C => (1 : ℕ)) X).1 h
  exact (hasFiniteLength_iff_exists_compositionValue _ Y).2 (hn.exists_of_epi f)

/-- In an abelian category, the middle term of a short exact sequence has finite length
exactly when both ends have finite length. -/
theorem hasFiniteLength_iff_of_shortExact {S : ShortComplex C} (hS : S.ShortExact) :
    HasFiniteLength S.X₂ ↔ HasFiniteLength S.X₁ ∧ HasFiniteLength S.X₃ := by
  constructor
  · intro h
    have := hS.mono_f
    have := hS.epi_g
    exact ⟨h.of_mono S.f, h.of_epi S.g⟩
  · rintro ⟨h₁, h₃⟩
    obtain ⟨n, hn⟩ :=
      (hasFiniteLength_iff_exists_compositionValue (fun _ : C => (1 : ℕ)) S.X₁).1 h₁
    obtain ⟨m, hm⟩ :=
      (hasFiniteLength_iff_exists_compositionValue (fun _ : C => (1 : ℕ)) S.X₃).1 h₃
    exact (hasFiniteLength_iff_exists_compositionValue _ S.X₂).2
      ⟨n + m, CompositionValue.of_shortExact hS hn hm⟩

/-- In an abelian category, an object has finite length exactly when it is Artinian and
Noetherian: its subobjects satisfy the descending and the ascending chain condition. -/
theorem hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject (X : C) :
    HasFiniteLength X ↔ IsArtinianObject X ∧ IsNoetherianObject X :=
  (hasFiniteLength_iff_exists_compositionValue (fun _ : C => (1 : ℕ)) X).trans
    (exists_compositionValue_iff_isArtinianObject_and_isNoetherianObject X)

end Abelian

section LocallyFinite

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]

variable {C} in
/-- In a finite abelian category every object `X` has a projective cover: an epimorphism
`p : P ⟶ X` from a projective object such that a morphism `q` to `P` is an epimorphism as
soon as `q ≫ p` is one. -/
theorem IsFiniteAbelian.exists_projectiveCover [IsFiniteAbelian k C] (X : C) :
    ∃ (P : C) (p : P ⟶ X), Projective P ∧ Epi p ∧
      ∀ (Q : C) (q : Q ⟶ P), Epi (q ≫ p) → Epi q := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have := IsFiniteAbelian.enoughProjectives (k := k) (C := C)
  exact TensorCat.exists_projectiveCover k (IsLocallyFinite.finite_hom (k := k))
    ⟨Projective.over X, Projective.π X, inferInstance, inferInstance⟩

end LocallyFinite

end TensorCat
