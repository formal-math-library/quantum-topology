import Canon.Other.Proofs.Category.Semisimple
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Semisimplicity from generalised inverses

A linear idempotent complete category with finite-dimensional spaces of morphisms in which every
morphism `f` has some `g` with `f ≫ g ≫ f = f` is semisimple.
-/

open CategoryTheory Limits Module

namespace Canon

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]

/-- Simple objects with projections and injections that add up to the identity exhibit an object
as semisimple. -/
theorem IsSemisimpleObject.of_total {X : C} {J : Type} [Fintype J] {f : J → C}
    (hf : ∀ i, Simple (f i)) (p : ∀ i, X ⟶ f i) (s : ∀ i, f i ⟶ X)
    (hone : ∀ i, s i ≫ p i = 𝟙 (f i)) (hzero : ∀ i j, i ≠ j → s i ≫ p j = 0)
    (htot : ∑ i, p i ≫ s i = 𝟙 X) : IsSemisimpleObject X := by
  classical
  let b : Bicone f :=
    { pt := X
      π := p
      ι := s
      ι_π := fun i j => by
        by_cases h : i = j
        · subst h; simp [hone]
        · rw [dif_neg h, hzero i j h] }
  exact ⟨_, _, fun i => hf _, b.whisker (Fintype.equivFin J).symm,
    ⟨(b.whiskerIsBilimitIff _).2 (isBilimitOfTotal b htot)⟩, ⟨Iso.refl _⟩⟩

variable [Linear k C]

/-- A retract of `X` whose idempotent is not the identity has a smaller endomorphism algebra. -/
theorem finrank_end_lt_of_retract {P X : C} [Module.Finite k (X ⟶ X)] (i : P ⟶ X)
    (r : X ⟶ P) (hir : i ≫ r = 𝟙 P) (hne : r ≫ i ≠ 𝟙 X) :
    finrank k (P ⟶ P) < finrank k (X ⟶ X) := by
  let L : (P ⟶ P) →ₗ[k] (X ⟶ X) :=
    { toFun := fun f => r ≫ f ≫ i
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
  have hinj : Function.Injective L := fun a b hab => by
    simpa [L, reassoc_of% hir, hir] using congrArg (fun f => i ≫ f ≫ r) hab
  have hlt : LinearMap.range L < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    obtain ⟨a, ha⟩ : 𝟙 X ∈ LinearMap.range L := htop ▸ Submodule.mem_top
    have h1 := congrArg (fun f => r ≫ i ≫ f) ha
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, reassoc_of% hir, Category.comp_id] at h1
    exact hne (h1.symm.trans ha)
  calc finrank k (P ⟶ P) = finrank k (LinearMap.range L) :=
        (LinearMap.finrank_range_of_inj hinj).symm
    _ < finrank k (⊤ : Submodule k (X ⟶ X)) := Submodule.finrank_lt_finrank_of_lt hlt
    _ = _ := finrank_top k _

/-- A retract of an object with finite-dimensional endomorphisms has finite-dimensional ones. -/
theorem finite_end_of_retract {P X : C} [Module.Finite k (X ⟶ X)] (i : P ⟶ X) (r : X ⟶ P)
    (hir : i ≫ r = 𝟙 P) : Module.Finite k (P ⟶ P) :=
  Module.Finite.of_injective ((Linear.leftComp k X r) ∘ₗ (Linear.rightComp k P i)) fun a b h ↦ by
    simpa [reassoc_of% hir, hir] using congrArg (fun f ↦ i ≫ f ≫ r) h

/-- In a linear idempotent complete category with generalised inverses of all morphisms, an object
with finite-dimensional endomorphisms is semisimple. -/
theorem isSemisimpleObject_of_generalisedInverse [IsIdempotentComplete C]
    (hinv : ∀ {A B : C} (f : A ⟶ B), ∃ g : B ⟶ A, f ≫ g ≫ f = f) (X : C)
    [Module.Finite k (X ⟶ X)] : IsSemisimpleObject X := by
  suffices ∀ n, ∀ X : C, Module.Finite k (X ⟶ X) → finrank k (X ⟶ X) = n → IsSemisimpleObject X from
    this _ X ‹_› rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro X _ hn
  by_cases h0 : 𝟙 X = 0
  · exact .of_total (J := Empty) (f := Empty.elim) (fun i => i.elim) (fun i => i.elim)
      (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (by simp [h0])
  by_cases hs : Simple X
  · exact .of_total (J := Unit) (f := fun _ => X) (fun _ => hs) (fun _ => 𝟙 X) (fun _ => 𝟙 X)
      (fun _ => by simp) (fun i j h => (h rfl).elim) (by simp)
  obtain ⟨Y, m, hm, hmne, hmiso⟩ :
      ∃ (Y : C) (m : Y ⟶ X) (_ : Mono m), m ≠ 0 ∧ ¬ IsIso m := by
    by_contra hall
    simp only [not_exists, not_and, not_not] at hall
    refine hs ⟨fun {Y} m hm => ⟨fun hi e => ?_, fun hne => hall Y m hm hne⟩⟩
    exact h0 (by rw [← IsIso.inv_hom_id m]; simp [e])
  obtain ⟨g, hg⟩ := hinv m
  have hmg : m ≫ g = 𝟙 Y := by rw [← cancel_mono m, Category.assoc, hg, Category.id_comp]
  have hgm : g ≫ m ≠ 𝟙 X := fun e => hmiso ⟨g, hmg, e⟩
  have hidem : (𝟙 X - g ≫ m) ≫ (𝟙 X - g ≫ m) = 𝟙 X - g ≫ m :=
    Idempotents.idem_of_id_sub_idem _ (by simp [Category.assoc, reassoc_of% hmg])
  obtain ⟨Q, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split X _ hidem
  have hir' : r ≫ i ≠ 𝟙 X := fun e => hmne (by
    rw [hri, sub_eq_self] at e
    calc m = m ≫ g ≫ m := hg.symm
      _ = 0 := by rw [e, comp_zero])
  obtain ⟨nY, fY, hfY, bY, ⟨hbY⟩, ⟨eY⟩⟩ :=
    IH _ (hn ▸ finrank_end_lt_of_retract k m g hmg hgm) Y (finite_end_of_retract k m g hmg) rfl
  obtain ⟨nQ, fQ, hfQ, bQ, ⟨hbQ⟩, ⟨eQ⟩⟩ :=
    IH _ (hn ▸ finrank_end_lt_of_retract k i r hir hir') Q (finite_end_of_retract k i r hir) rfl
  have hmr : m ≫ r = 0 := by
    calc m ≫ r = m ≫ (r ≫ i) ≫ r := by simp [hir]
      _ = 0 := by simp [hri, Preadditive.comp_sub, reassoc_of% hmg]
  have hig : i ≫ g = 0 := by
    calc i ≫ g = i ≫ (r ≫ i) ≫ g := by simp [reassoc_of% hir]
      _ = 0 := by simp [hri, Preadditive.sub_comp, hmg]
  refine .of_total (J := Fin nY ⊕ Fin nQ) (f := Sum.elim fY fQ) (Sum.rec hfY hfQ)
    (Sum.rec (fun a => g ≫ eY.hom ≫ bY.π a) (fun a => r ≫ eQ.hom ≫ bQ.π a))
    (Sum.rec (fun a => bY.ι a ≫ eY.inv ≫ m) (fun a => bQ.ι a ≫ eQ.inv ≫ i)) ?_ ?_ ?_
  · rintro (a | a) <;> simp [reassoc_of% hmg, reassoc_of% hir]
  · rintro (a | a) (b | b) hab
    · change (bY.ι a ≫ eY.inv ≫ m) ≫ g ≫ eY.hom ≫ bY.π b = 0
      simp only [Category.assoc, reassoc_of% hmg, Iso.inv_hom_id_assoc]
      exact bicone_ι_π_ne bY fun e => hab (congrArg Sum.inl e)
    · change (bY.ι a ≫ eY.inv ≫ m) ≫ r ≫ eQ.hom ≫ bQ.π b = 0
      simp only [Category.assoc]
      rw [reassoc_of% hmr]
      simp
    · change (bQ.ι a ≫ eQ.inv ≫ i) ≫ g ≫ eY.hom ≫ bY.π b = 0
      simp only [Category.assoc]
      rw [reassoc_of% hig]
      simp
    · change (bQ.ι a ≫ eQ.inv ≫ i) ≫ r ≫ eQ.hom ≫ bQ.π b = 0
      simp only [Category.assoc, reassoc_of% hir, Iso.inv_hom_id_assoc]
      exact bicone_ι_π_ne bQ fun e => hab (congrArg Sum.inr e)
  · rw [Fintype.sum_sum_type]
    have hY : ∑ a, (g ≫ eY.hom ≫ bY.π a) ≫ bY.ι a ≫ eY.inv ≫ m = g ≫ m := by
      have := congrArg (fun f => g ≫ eY.hom ≫ f ≫ eY.inv ≫ m) (IsBilimit.total hbY)
      simpa [Preadditive.comp_sum, Preadditive.sum_comp] using this
    have hQ : ∑ a, (r ≫ eQ.hom ≫ bQ.π a) ≫ bQ.ι a ≫ eQ.inv ≫ i = r ≫ i := by
      have := congrArg (fun f => r ≫ eQ.hom ≫ f ≫ eQ.inv ≫ i) (IsBilimit.total hbQ)
      simpa [Preadditive.comp_sum, Preadditive.sum_comp] using this
    dsimp only
    refine (congrArg₂ (· + ·) hY hQ).trans ?_
    rw [hri, add_sub_cancel]

/-- Schur's lemma from generalised inverses: a nonzero morphism between simple objects is an
isomorphism. -/
theorem isIso_of_generalisedInverse [IsIdempotentComplete C]
    (hinv : ∀ {A B : C} (f : A ⟶ B), ∃ g : B ⟶ A, f ≫ g ≫ f = f) {X Y : C} [Simple X] [Simple Y]
    {f : X ⟶ Y} (hf : f ≠ 0) : IsIso f := by
  obtain ⟨g, hg⟩ := hinv f
  obtain ⟨Q, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split X (f ≫ g)
    (by rw [Category.assoc, reassoc_of% hg])
  have hi : i ≠ 0 := fun e => hf (by rw [← hg, ← Category.assoc, ← hri, e, comp_zero, zero_comp])
  have : Mono i := SplitMono.mono ⟨r, hir⟩
  have : IsIso i := isIso_of_mono_of_nonzero hi
  have hfg : f ≫ g = 𝟙 X := by rw [← hri, IsIso.eq_inv_of_hom_inv_id hir, IsIso.inv_hom_id]
  have : Mono f := SplitMono.mono ⟨g, hfg⟩
  exact isIso_of_mono_of_nonzero hf

/-- A linear idempotent complete category with finite-dimensional spaces of morphisms and
generalised inverses of all morphisms is semisimple. -/
theorem isSemisimpleCategory_of_generalisedInverse [IsIdempotentComplete C]
    [∀ A B : C, Module.Finite k (A ⟶ B)]
    (hinv : ∀ {A B : C} (f : A ⟶ B), ∃ g : B ⟶ A, f ≫ g ≫ f = f) :
    IsSemisimpleCategory C :=
  { isSemisimpleObject := fun X => isSemisimpleObject_of_generalisedInverse k hinv X
    isIso_of_ne_zero := fun _ _ _ hf => isIso_of_generalisedInverse hinv hf }

end Canon
