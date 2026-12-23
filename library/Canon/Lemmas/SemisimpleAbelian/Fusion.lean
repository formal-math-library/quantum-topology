/-
Recognition of semisimple, locally finite, finite, multifusion and fusion categories from
a Schur class of objects whose finite direct sums exhaust the category.
-/
import Canon.Lemmas.SemisimpleAbelian.Schur
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Recognising semisimple and fusion categories

The classes of `Canon.TensorCat.Basic` are derived for a category whose objects are the
finite biproducts of the objects of a Schur class (a class among which every non-zero
morphism is an isomorphism), on top of `Canon.Lemmas.SemisimpleAbelian.Schur`: first
finite length and semisimplicity, then the linear and monoidal classes.
-/

universe w v u

/-!
## Finite length and semisimplicity from direct sum decompositions

* `hasFiniteLength_of_decomposition`, `hasFiniteLength_of_bicone`: in a preadditive
  category with split idempotents, a finite direct sum of simple objects has finite
  length in the sense of `TensorCat.HasFiniteLength` (one summand is split off at a time).
* `exists_bicone_not_isZero`: zero summands can be left out of a decomposition.
* `isSemisimple_of_schur`, `hasFiniteLength_of_schur`: if every object is a finite
  biproduct of objects of a Schur class, the category is semisimple and all its objects
  have finite length.
-/

namespace SemisimpleAbelian

open CategoryTheory CategoryTheory.Limits TensorCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A direct sum of finitely many simple objects, given by inclusions `ι a` and
projections `π a` indexed by a finite set `s`, has finite length. -/
theorem hasFiniteLength_of_decomposition [IsIdempotentComplete C] {α : Type*}
    [DecidableEq α] (S : α → C) (hS : ∀ a, Simple (S a)) (s : Finset α) :
    ∀ (X : C) (ι : ∀ a, S a ⟶ X) (π : ∀ a, X ⟶ S a),
      (∀ a ∈ s, ι a ≫ π a = 𝟙 (S a)) → (∀ a ∈ s, ∀ a' ∈ s, a ≠ a' → ι a ≫ π a' = 0) →
      ∑ a ∈ s, π a ≫ ι a = 𝟙 X → HasFiniteLength X := by
  induction s using Finset.induction_on with
  | empty =>
    intro X ι π _ _ htot
    refine HasFiniteLength.zero X ?_
    rw [IsZero.iff_id_eq_zero, ← htot, Finset.sum_empty]
  | insert a₀ s ha₀ ih =>
    intro X ι π hself horth htot
    have hjp : ι a₀ ≫ π a₀ = 𝟙 (S a₀) := hself a₀ (Finset.mem_insert_self a₀ s)
    have hidem : (𝟙 X - π a₀ ≫ ι a₀) ≫ (𝟙 X - π a₀ ≫ ι a₀) = 𝟙 X - π a₀ ≫ ι a₀ := by
      apply Idempotents.idem_of_id_sub_idem
      rw [Category.assoc, ← Category.assoc (ι a₀), hjp, Category.id_comp]
    obtain ⟨K, i, q, hiq, hqi⟩ := IsIdempotentComplete.idempotents_split X _ hidem
    have hmono : Mono i := mono_of_mono_fac hiq
    have hie : i ≫ (𝟙 X - π a₀ ≫ ι a₀) = i := by
      rw [← hqi, ← Category.assoc, hiq, Category.id_comp]
    have w : i ≫ π a₀ = 0 := by
      rw [← hie, Category.assoc, Preadditive.sub_comp, Category.id_comp, Category.assoc, hjp,
        Category.comp_id, sub_self, comp_zero]
    have hsum : ∑ a ∈ s, π a ≫ ι a = 𝟙 X - π a₀ ≫ ι a₀ := by
      rw [Finset.sum_insert ha₀] at htot
      rw [← htot, add_sub_cancel_left]
    have hne : ∀ a ∈ s, a ≠ a₀ := fun a ha h => ha₀ (h ▸ ha)
    have hK : HasFiniteLength K := by
      refine ih K (fun a => ι a ≫ q) (fun a => i ≫ π a) ?_ ?_ ?_
      · intro a ha
        have h0 : ι a ≫ π a₀ = 0 :=
          horth a (Finset.mem_insert_of_mem ha) a₀ (Finset.mem_insert_self a₀ s) (hne a ha)
        rw [Category.assoc, ← Category.assoc q, hqi, Preadditive.sub_comp, Category.id_comp,
          Preadditive.comp_sub, hself a (Finset.mem_insert_of_mem ha), Category.assoc,
          ← Category.assoc (ι a), h0, zero_comp, sub_zero]
      · intro a ha a' ha' hneq
        have h0 : ι a ≫ π a₀ = 0 :=
          horth a (Finset.mem_insert_of_mem ha) a₀ (Finset.mem_insert_self a₀ s) (hne a ha)
        rw [Category.assoc, ← Category.assoc q, hqi, Preadditive.sub_comp, Category.id_comp,
          Preadditive.comp_sub,
          horth a (Finset.mem_insert_of_mem ha) a' (Finset.mem_insert_of_mem ha') hneq,
          Category.assoc, ← Category.assoc (ι a), h0, zero_comp, sub_zero]
      · have : ∑ a ∈ s, (i ≫ π a) ≫ ι a ≫ q = i ≫ (∑ a ∈ s, π a ≫ ι a) ≫ q := by
          rw [Preadditive.sum_comp, Preadditive.comp_sum]
          exact Finset.sum_congr rfl fun a _ => by simp only [Category.assoc]
        rw [this, hsum, ← Category.assoc, hie, hiq]
    refine HasFiniteLength.step i (π a₀) w hmono
      ⟨CokernelCofork.IsColimit.ofπ (π a₀) w (fun g' _ => ι a₀ ≫ g') ?_ ?_⟩ hK (hS a₀)
    · intro Z' g' eq'
      have h1 : (𝟙 X - π a₀ ≫ ι a₀) ≫ g' = 0 := by
        rw [← hqi, Category.assoc, eq', comp_zero]
      rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero, Category.assoc] at h1
      exact h1.symm
    · intro Z' g' _ m hm
      rw [← hm, ← Category.assoc, hjp, Category.id_comp]

/-- An object isomorphic to the point of a bilimit bicone over finitely many simple
objects has finite length. -/
theorem hasFiniteLength_of_bicone [IsIdempotentComplete C] {X : C} {n : ℕ} {S : Fin n → C}
    (b : Bicone S) (hb : b.IsBilimit) (φ : X ≅ b.pt) (hS : ∀ a, Simple (S a)) :
    HasFiniteLength X := by
  refine hasFiniteLength_of_decomposition S hS Finset.univ X (fun a => b.ι a ≫ φ.inv)
    (fun a => φ.hom ≫ b.π a) ?_ ?_ ?_
  · intro a _
    rw [Category.assoc, ← Category.assoc φ.inv, Iso.inv_hom_id, Category.id_comp,
      bicone_ι_π_self]
  · intro a _ a' _ hne
    rw [Category.assoc, ← Category.assoc φ.inv, Iso.inv_hom_id, Category.id_comp,
      bicone_ι_π_ne b hne]
  · have : ∑ a, (φ.hom ≫ b.π a) ≫ b.ι a ≫ φ.inv = φ.hom ≫ (∑ a, b.π a ≫ b.ι a) ≫ φ.inv := by
      rw [Preadditive.sum_comp, Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun a _ => by simp only [Category.assoc]
    rw [this, IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id]

/-- The zero summands of a finite biproduct decomposition can be left out: the remaining
summands still form a bilimit bicone with the same point. -/
theorem exists_bicone_not_isZero {n : ℕ} {S : Fin n → C} (b : Bicone S) (hb : b.IsBilimit) :
    ∃ (m : ℕ) (c : Fin m → Fin n) (b' : Bicone fun j => S (c j)),
      (∀ j, ¬ IsZero (S (c j))) ∧ Nonempty b'.IsBilimit ∧ b'.pt = b.pt := by
  classical
  obtain ⟨m, ⟨e⟩⟩ : ∃ m, Nonempty ({a : Fin n // ¬ IsZero (S a)} ≃ Fin m) :=
    ⟨_, ⟨Fintype.equivFin _⟩⟩
  have hinj : Function.Injective fun j : Fin m => (e.symm j).1 :=
    Subtype.val_injective.comp e.symm.injective
  have htot : ∑ j : Fin m, b.π (e.symm j).1 ≫ b.ι (e.symm j).1 = 𝟙 b.pt := by
    rw [← IsBilimit.total hb,
      Equiv.sum_comp e.symm fun x : {a : Fin n // ¬ IsZero (S a)} => b.π x.1 ≫ b.ι x.1,
      ← Finset.sum_subtype (Finset.univ.filter fun a => ¬ IsZero (S a)) (by simp)
        fun a => b.π a ≫ b.ι a]
    refine Finset.sum_filter_of_ne fun a _ ha hz => ha ?_
    rw [hz.eq_of_src (b.ι a) 0, comp_zero]
  refine ⟨m, fun j => (e.symm j).1,
    { pt := b.pt, π := fun j => b.π (e.symm j).1, ι := fun j => b.ι (e.symm j).1,
      ι_π := fun j j' => ?_ }, fun j => (e.symm j).2, ⟨isBilimitOfTotal _ htot⟩, rfl⟩
  by_cases h : j = j'
  · subst h
    simp
  · rw [dif_neg h, bicone_ι_π_ne b fun h' => h (hinj h')]

section Class

variable (P : C → Prop)

/-- A biproduct decomposition of every object into objects of `P` gives a cover of every
object by objects of `P`, the hypothesis of `SemisimpleAbelian.exists_abelian_of_schur`. -/
theorem exists_cover_of_forall_bicone
    (hdec : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ a, P (S a)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) (X : C) :
    ∃ (n : ℕ) (S : Fin n → C) (ι : ∀ a, S a ⟶ X) (π : ∀ a, X ⟶ S a),
      (∀ a, P (S a)) ∧ ∑ a, π a ≫ ι a = 𝟙 X := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨φ⟩⟩ := hdec X
  exact exists_cover_of_bicone P b hb φ hS

/-- A biproduct decomposition of every object into objects of `P` can be taken with
non-zero summands only. -/
theorem forall_bicone_not_isZero
    (hdec : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ a, P (S a)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) (X : C) :
    ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ a, P (S a) ∧ ¬ IsZero (S a)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨φ⟩⟩ := hdec X
  obtain ⟨m, c, b', hc, hb', hpt⟩ := exists_bicone_not_isZero b hb
  exact ⟨m, fun j => S (c j), b', fun j => ⟨hS (c j), hc j⟩, hb', ⟨φ ≪≫ eqToIso hpt.symm⟩⟩

/-- If every object is a finite biproduct of objects of a Schur class, every object is a
finite biproduct of simple objects of that class. -/
theorem forall_bicone_simple
    (schur : ∀ {S T : C}, P S → P T → ∀ t : S ⟶ T, t ≠ 0 → IsIso t)
    (hdec : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ a, P (S a)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) (X : C) :
    ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ a, P (S a) ∧ Simple (S a)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  obtain ⟨n, S, b, hS, hb, hφ⟩ := forall_bicone_not_isZero P hdec X
  exact ⟨n, S, b, fun a => ⟨(hS a).1, simple_of_schur P schur
    (exists_cover_of_forall_bicone P hdec) (hS a).1 (hS a).2⟩, hb, hφ⟩

variable (C) in
/-- If every object is a finite biproduct of objects of a Schur class, the category is
semisimple. -/
theorem isSemisimple_of_schur
    (schur : ∀ {S T : C}, P S → P T → ∀ t : S ⟶ T, t ≠ 0 → IsIso t)
    (hdec : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ a, P (S a)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) :
    IsSemisimple C := by
  refine ⟨fun X => ?_⟩
  obtain ⟨n, S, b, hS, hb, hφ⟩ := forall_bicone_simple P schur hdec X
  exact IsSemisimpleObject.of_bicone ⟨n, S, b, fun a => (hS a).2, hb, hφ⟩

/-- If every object is a finite biproduct of objects of a Schur class, and the category
has a zero object and binary biproducts, every object has finite length. -/
theorem hasFiniteLength_of_schur [HasZeroObject C] [HasBinaryBiproducts C]
    (schur : ∀ {S T : C}, P S → P T → ∀ t : S ⟶ T, t ≠ 0 → IsIso t)
    (hdec : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ a, P (S a)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) (X : C) :
    HasFiniteLength X := by
  have := isIdempotentComplete_of_schur C P schur (exists_cover_of_forall_bicone P hdec)
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨φ⟩⟩ := forall_bicone_simple P schur hdec X
  exact hasFiniteLength_of_bicone b hb φ fun a => (hS a).2

end Class

end SemisimpleAbelian

/-!
## Recognising fusion categories

Let `C` be a `k`-linear category with finite biproducts and `P` a class of objects such
that every non-zero morphism between objects of `P` is an isomorphism and every object of
`C` is a finite biproduct of objects of `P`. Then

* `finite_hom_of_schur`: morphism spaces are finite dimensional if those between objects
  of `P` are;
* `isLocallyFinite_of_schur`: `C` is locally finite (in particular abelian);
* `isFiniteAbelian_of_schur`: `C` is finite if finitely many objects contain a copy of
  every non-zero object of `P`;
* `isMultifusion_of_schur`, `isFusion_of_schur`: a monoidal `C` that is rigid with
  bilinear tensor product is multifusion, and fusion if the endomorphisms of the unit
  are the scalars.

`isFusion_of_family` and `isFusion_of_split_family` are the same statement for a finite
family `S : I → C` in place of the class, the second with the Schur property in its split
form: the endomorphisms of each `S i` are scalars and there are no non-zero morphisms
between different members.
-/

namespace SemisimpleAbelian

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- If `X` and `Y` are covered by finitely many objects `S a`, `T b` and all the spaces
`S a ⟶ T b` are finite dimensional, then so is `X ⟶ Y`. -/
theorem finite_hom_of_cover {X Y : C} {α β : Type*} [Fintype α] [Fintype β] {S : α → C}
    {T : β → C} (ι : ∀ a, S a ⟶ X) (π : ∀ a, X ⟶ S a) (hX : ∑ a, π a ≫ ι a = 𝟙 X)
    (ι' : ∀ b, T b ⟶ Y) (π' : ∀ b, Y ⟶ T b) (hY : ∑ b, π' b ≫ ι' b = 𝟙 Y)
    (hfin : ∀ a b, Module.Finite k (S a ⟶ T b)) : Module.Finite k (X ⟶ Y) := by
  have := hfin
  refine FiniteDimensional.of_injective
    (LinearMap.pi fun a => LinearMap.pi fun b =>
      (Linear.rightComp k (S a) (π' b)).comp (Linear.leftComp k Y (ι a)) :
      (X ⟶ Y) →ₗ[k] (∀ a b, S a ⟶ T b)) ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  refine eq_zero_of_forall_ι_comp ι π hX f fun a => ?_
  refine eq_zero_of_forall_comp_π ι' π' hY (ι a ≫ f) fun b => ?_
  exact congrFun (congrFun hf a) b

section Class

variable (P : C → Prop)

/-- Morphism spaces are finite dimensional as soon as those between the objects of a
class covering every object are. -/
theorem finite_hom_of_schur
    (hfin : ∀ S T : C, P S → P T → Module.Finite k (S ⟶ T))
    (hdec : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C) (ι : ∀ a, S a ⟶ X) (π : ∀ a, X ⟶ S a),
      (∀ a, P (S a)) ∧ ∑ a, π a ≫ ι a = 𝟙 X) (X Y : C) : Module.Finite k (X ⟶ Y) := by
  obtain ⟨n, S, ι, π, hS, hX⟩ := hdec X
  obtain ⟨m, T, ι', π', hT, hY⟩ := hdec Y
  exact finite_hom_of_cover k ι π hX ι' π' hY fun a b => hfin _ _ (hS a) (hT b)

/-- A linear category with finite biproducts whose objects are the finite biproducts of
the objects of a Schur class with finite-dimensional morphism spaces is locally finite. -/
theorem isLocallyFinite_of_schur [HasFiniteBiproducts C]
    (schur : ∀ {S T : C}, P S → P T → ∀ t : S ⟶ T, t ≠ 0 → IsIso t)
    (hfin : ∀ S T : C, P S → P T → Module.Finite k (S ⟶ T))
    (hdec : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ a, P (S a)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) :
    IsLocallyFinite k C := by
  have : HasZeroObject C := hasZeroObject_of_hasFiniteBiproducts C
  have : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
  exact
    { abelian := exists_abelian_of_schur C P schur (exists_cover_of_forall_bicone P hdec)
      finite_hom := finite_hom_of_schur k P hfin (exists_cover_of_forall_bicone P hdec)
      hasFiniteLength := hasFiniteLength_of_schur P schur hdec }

omit [Linear k C] in
/-- If finitely many objects `R j` contain an isomorphic copy of every non-zero object of
a Schur class covering every object, there are finitely many simple objects up to
isomorphism: the simple ones among the `R j`. -/
theorem exists_finite_simples_of_schur
    (schur : ∀ {S T : C}, P S → P T → ∀ t : S ⟶ T, t ≠ 0 → IsIso t)
    (hdec : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C) (ι : ∀ a, S a ⟶ X) (π : ∀ a, X ⟶ S a),
      (∀ a, P (S a)) ∧ ∑ a, π a ≫ ι a = 𝟙 X)
    {m : ℕ} (R : Fin m → C) (hR : ∀ A : C, P A → IsZero A ∨ ∃ j, Nonempty (A ≅ R j)) :
    ∃ (n : ℕ) (S : Fin n → C),
      (∀ i, Simple (S i)) ∧ ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i) := by
  classical
  obtain ⟨n, ⟨e⟩⟩ : ∃ n, Nonempty ({j : Fin m // Simple (R j)} ≃ Fin n) :=
    ⟨_, ⟨Fintype.equivFin _⟩⟩
  refine ⟨n, fun t => R (e.symm t).1, fun t => (e.symm t).2, fun X hX => ?_⟩
  obtain ⟨A, hA, ⟨φ⟩⟩ := exists_iso_of_simple P schur hdec X
  rcases hR A hA with h0 | ⟨j, ⟨ψ⟩⟩
  · exact absurd (h0.of_iso φ.symm) (Simple.not_isZero X)
  · have hj : Simple (R j) := Simple.of_iso (φ.symm ≪≫ ψ).symm
    exact ⟨e ⟨j, hj⟩, ⟨(φ.symm ≪≫ ψ) ≪≫
      eqToIso (congrArg (fun t : {j : Fin m // Simple (R j)} => R t.1)
        (e.symm_apply_apply ⟨j, hj⟩).symm)⟩⟩

/-- If moreover finitely many objects `R j` contain an isomorphic copy of every non-zero
object of the Schur class, the category is finite: it has enough projectives (every
object is projective) and finitely many simple objects up to isomorphism. -/
theorem isFiniteAbelian_of_schur [HasFiniteBiproducts C]
    (schur : ∀ {S T : C}, P S → P T → ∀ t : S ⟶ T, t ≠ 0 → IsIso t)
    (hfin : ∀ S T : C, P S → P T → Module.Finite k (S ⟶ T))
    (hdec : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ a, P (S a)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt))
    {m : ℕ} (R : Fin m → C) (hR : ∀ A : C, P A → IsZero A ∨ ∃ j, Nonempty (A ≅ R j)) :
    IsFiniteAbelian k C :=
  { toIsLocallyFinite := isLocallyFinite_of_schur k P schur hfin hdec
    enoughProjectives := enoughProjectives_of_regular C
      (exists_regular_of_schur P schur (exists_cover_of_forall_bicone P hdec))
    finite_simples :=
      exists_finite_simples_of_schur P schur (exists_cover_of_forall_bicone P hdec) R hR }

variable [MonoidalCategory C]

/-- Recognition of multifusion categories: a rigid monoidal linear category with bilinear
tensor product and finite biproducts, whose objects are the finite biproducts of the
objects of a Schur class with finitely many isomorphism classes and finite-dimensional
morphism spaces. -/
theorem isMultifusion_of_schur [HasFiniteBiproducts C]
    (schur : ∀ {S T : C}, P S → P T → ∀ t : S ⟶ T, t ≠ 0 → IsIso t)
    (hfin : ∀ S T : C, P S → P T → Module.Finite k (S ⟶ T))
    (hdec : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ a, P (S a)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt))
    {m : ℕ} (R : Fin m → C) (hR : ∀ A : C, P A → IsZero A ∨ ∃ j, Nonempty (A ≅ R j))
    (hrigid : Nonempty (RigidCategory C)) (hadd : MonoidalPreadditive C)
    (hlin : MonoidalLinear k C) : IsMultifusion k C := by
  have h1 := isFiniteAbelian_of_schur k P schur hfin hdec R hR
  have h2 := isSemisimple_of_schur C P schur hdec
  exact
    { toIsLocallyFinite := h1.toIsLocallyFinite
      rigid := hrigid
      monoidalPreadditiveB := hadd
      monoidalLinear := hlin
      enoughProjectives := h1.enoughProjectives
      finite_simples := h1.finite_simples
      isSemisimpleObject := h2.isSemisimpleObject }

/-- Recognition of fusion categories: a multifusion category as in
`isMultifusion_of_schur` in which the endomorphisms of the unit object are the scalars. -/
theorem isFusion_of_schur [HasFiniteBiproducts C]
    (schur : ∀ {S T : C}, P S → P T → ∀ t : S ⟶ T, t ≠ 0 → IsIso t)
    (hfin : ∀ S T : C, P S → P T → Module.Finite k (S ⟶ T))
    (hdec : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ a, P (S a)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt))
    {m : ℕ} (R : Fin m → C) (hR : ∀ A : C, P A → IsZero A ∨ ∃ j, Nonempty (A ≅ R j))
    (hrigid : Nonempty (RigidCategory C)) (hadd : MonoidalPreadditive C)
    (hlin : MonoidalLinear k C)
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) : IsFusion k C := by
  have h := isMultifusion_of_schur k P schur hfin hdec R hR hrigid hadd hlin
  exact { toIsMultifusion := h, unit_end := hunit }

end Class

section Family

variable {I : Type*} (S : I → C)

omit [Linear k C] in
/-- A family of objects gives a Schur class, the class of its members, when every
morphism between members is zero or an isomorphism. -/
theorem schur_range_of_family (hschur : ∀ i j (f : S i ⟶ S j), f = 0 ∨ IsIso f)
    {X Y : C} (hX : X ∈ Set.range S) (hY : Y ∈ Set.range S) (t : X ⟶ Y) (ht : t ≠ 0) :
    IsIso t := by
  obtain ⟨i, rfl⟩ := hX
  obtain ⟨j, rfl⟩ := hY
  exact (hschur i j t).resolve_left ht

omit [Linear k C] in
/-- A decomposition of every object into members of a family is a decomposition into
objects of the class of its members. -/
theorem forall_bicone_range_of_family
    (hdec : ∀ X : C, ∃ (n : ℕ) (c : Fin n → I) (b : Bicone fun a => S (c a)),
      Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) (X : C) :
    ∃ (n : ℕ) (T : Fin n → C) (b : Bicone T),
      (∀ a, T a ∈ Set.range S) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  obtain ⟨n, c, b, hb, hφ⟩ := hdec X
  exact ⟨n, fun a => S (c a), b, fun a => ⟨c a, rfl⟩, hb, hφ⟩

omit [Linear k C] in
/-- A family of objects in which every morphism between members is zero or an
isomorphism, and whose finite biproducts exhaust the category, makes it semisimple. -/
theorem isSemisimple_of_family
    (hschur : ∀ i j (f : S i ⟶ S j), f = 0 ∨ IsIso f)
    (hdec : ∀ X : C, ∃ (n : ℕ) (c : Fin n → I) (b : Bicone fun a => S (c a)),
      Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) : IsSemisimple C :=
  isSemisimple_of_schur C (· ∈ Set.range S) (schur_range_of_family S hschur)
    (forall_bicone_range_of_family S hdec)

/-- A linear category with finite biproducts is locally finite when its objects are the
finite biproducts of the members of a family in which every morphism between members is
zero or an isomorphism and the spaces `S i ⟶ S j` are finite dimensional. -/
theorem isLocallyFinite_of_family [HasFiniteBiproducts C]
    (hschur : ∀ i j (f : S i ⟶ S j), f = 0 ∨ IsIso f)
    (hfin : ∀ i j, Module.Finite k (S i ⟶ S j))
    (hdec : ∀ X : C, ∃ (n : ℕ) (c : Fin n → I) (b : Bicone fun a => S (c a)),
      Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) : IsLocallyFinite k C := by
  refine isLocallyFinite_of_schur k (· ∈ Set.range S) (schur_range_of_family S hschur) ?_
    (forall_bicone_range_of_family S hdec)
  rintro X Y ⟨i, rfl⟩ ⟨j, rfl⟩
  exact hfin i j

omit [Preadditive C] [Linear k C] in
/-- The members of a finite family, listed, contain every object of the class of its
members. -/
theorem exists_list_of_family [Finite I] :
    ∃ (m : ℕ) (R : Fin m → C),
      ∀ A : C, A ∈ Set.range S → IsZero A ∨ ∃ j, Nonempty (A ≅ R j) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  refine ⟨m, fun j => S (e.symm j), ?_⟩
  rintro A ⟨i, rfl⟩
  exact Or.inr ⟨e i, ⟨eqToIso (congrArg S (e.symm_apply_apply i).symm)⟩⟩

variable [MonoidalCategory C]

/-- Recognition of multifusion categories from a finite family of simple objects: every
morphism between members of `S` is zero or an isomorphism, the spaces `S i ⟶ S j` are
finite dimensional, and every object is a finite biproduct of members. -/
theorem isMultifusion_of_family [HasFiniteBiproducts C] [Finite I]
    (hschur : ∀ i j (f : S i ⟶ S j), f = 0 ∨ IsIso f)
    (hfin : ∀ i j, Module.Finite k (S i ⟶ S j))
    (hdec : ∀ X : C, ∃ (n : ℕ) (c : Fin n → I) (b : Bicone fun a => S (c a)),
      Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt))
    (hrigid : Nonempty (RigidCategory C)) (hadd : MonoidalPreadditive C)
    (hlin : MonoidalLinear k C) : IsMultifusion k C := by
  obtain ⟨m, R, hR⟩ := exists_list_of_family S
  refine isMultifusion_of_schur k (· ∈ Set.range S) (schur_range_of_family S hschur) ?_
    (forall_bicone_range_of_family S hdec) R hR hrigid hadd hlin
  rintro X Y ⟨i, rfl⟩ ⟨j, rfl⟩
  exact hfin i j

/-- Recognition of fusion categories from a finite family of simple objects, as
`isMultifusion_of_family`, with the endomorphisms of the unit object the scalars. -/
theorem isFusion_of_family [HasFiniteBiproducts C] [Finite I]
    (hschur : ∀ i j (f : S i ⟶ S j), f = 0 ∨ IsIso f)
    (hfin : ∀ i j, Module.Finite k (S i ⟶ S j))
    (hdec : ∀ X : C, ∃ (n : ℕ) (c : Fin n → I) (b : Bicone fun a => S (c a)),
      Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt))
    (hrigid : Nonempty (RigidCategory C)) (hadd : MonoidalPreadditive C)
    (hlin : MonoidalLinear k C)
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) : IsFusion k C :=
  { toIsMultifusion := isMultifusion_of_family k S hschur hfin hdec hrigid hadd hlin
    unit_end := hunit }

end Family

section Split

variable {I : Type*} (S : I → C)

/-- The split form of the Schur property: if the endomorphisms of each member of a family
are scalars and there are no non-zero morphisms between different members, every morphism
between members is zero or an isomorphism. -/
theorem eq_zero_or_isIso_of_split
    (hend : ∀ i (f : S i ⟶ S i), ∃ c : k, f = c • 𝟙 (S i))
    (horth : ∀ i j, i ≠ j → ∀ f : S i ⟶ S j, f = 0) (i j : I) (f : S i ⟶ S j) :
    f = 0 ∨ IsIso f := by
  by_cases hij : i = j
  · subst hij
    obtain ⟨c, rfl⟩ := hend i f
    by_cases hc : c = 0
    · left
      rw [hc, zero_smul]
    · right
      refine ⟨c⁻¹ • 𝟙 (S i), ?_, ?_⟩ <;>
        rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul]
      · rw [mul_inv_cancel₀ hc, one_smul]
      · rw [inv_mul_cancel₀ hc, one_smul]
  · exact Or.inl (horth i j hij f)

/-- In the split form of the Schur property the morphism spaces between members of the
family are finite dimensional. -/
theorem finite_hom_of_split
    (hend : ∀ i (f : S i ⟶ S i), ∃ c : k, f = c • 𝟙 (S i))
    (horth : ∀ i j, i ≠ j → ∀ f : S i ⟶ S j, f = 0) (i j : I) :
    Module.Finite k (S i ⟶ S j) := by
  by_cases hij : i = j
  · subst hij
    refine Module.Finite.of_surjective (LinearMap.toSpanSingleton k _ (𝟙 (S i))) fun f => ?_
    obtain ⟨c, rfl⟩ := hend i f
    exact ⟨c, rfl⟩
  · have : Subsingleton (S i ⟶ S j) :=
      ⟨fun f g => by rw [horth i j hij f, horth i j hij g]⟩
    infer_instance

variable [MonoidalCategory C]

/-- Recognition of multifusion categories from a finite family of split simple objects:
the endomorphisms of the members of `S` are scalars, there are no non-zero morphisms
between different members, and every object is a finite biproduct of members. -/
theorem isMultifusion_of_split_family [HasFiniteBiproducts C] [Finite I]
    (hend : ∀ i (f : S i ⟶ S i), ∃ c : k, f = c • 𝟙 (S i))
    (horth : ∀ i j, i ≠ j → ∀ f : S i ⟶ S j, f = 0)
    (hdec : ∀ X : C, ∃ (n : ℕ) (c : Fin n → I) (b : Bicone fun a => S (c a)),
      Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt))
    (hrigid : Nonempty (RigidCategory C)) (hadd : MonoidalPreadditive C)
    (hlin : MonoidalLinear k C) : IsMultifusion k C :=
  isMultifusion_of_family k S (eq_zero_or_isIso_of_split k S hend horth)
    (finite_hom_of_split k S hend horth) hdec hrigid hadd hlin

/-- Recognition of fusion categories from a finite family of split simple objects, as
`isMultifusion_of_split_family`, with the endomorphisms of the unit object the scalars. -/
theorem isFusion_of_split_family [HasFiniteBiproducts C] [Finite I]
    (hend : ∀ i (f : S i ⟶ S i), ∃ c : k, f = c • 𝟙 (S i))
    (horth : ∀ i j, i ≠ j → ∀ f : S i ⟶ S j, f = 0)
    (hdec : ∀ X : C, ∃ (n : ℕ) (c : Fin n → I) (b : Bicone fun a => S (c a)),
      Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt))
    (hrigid : Nonempty (RigidCategory C)) (hadd : MonoidalPreadditive C)
    (hlin : MonoidalLinear k C)
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) : IsFusion k C :=
  isFusion_of_family k S (eq_zero_or_isIso_of_split k S hend horth)
    (finite_hom_of_split k S hend horth) hdec hrigid hadd hlin hunit

end Split

section Converse

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- Schur's lemma: in a locally finite category the simple objects form a Schur class. -/
theorem isIso_of_simple_of_isLocallyFinite [IsLocallyFinite k C] {S T : C} (hS : Simple S)
    (hT : Simple T) (t : S ⟶ T) (ht : t ≠ 0) : IsIso t := by
  have := IsLocallyFinite.hasKernels k C
  exact isIso_of_hom_simple ht

/-- In a locally finite semisimple category every morphism is von Neumann regular: the
hypothesis of the first part of `Canon.Lemmas.SemisimpleAbelian.Schur` holds. -/
theorem exists_regular_of_isSemisimple [IsLocallyFinite k C] [IsSemisimple C] {X Y : C}
    (f : X ⟶ Y) : ∃ g : Y ⟶ X, f ≫ g ≫ f = f :=
  exists_regular_of_schur (fun Z : C => Simple Z) (isIso_of_simple_of_isLocallyFinite k)
    (exists_cover_of_forall_bicone (fun Z : C => Simple Z) (exists_bicone_simple k)) f

/-- In a locally finite category every idempotent splits. -/
theorem isIdempotentComplete_of_isLocallyFinite [IsLocallyFinite k C] :
    IsIdempotentComplete C :=
  letI := IsLocallyFinite.toAbelian k C
  inferInstance

end Converse

end SemisimpleAbelian
