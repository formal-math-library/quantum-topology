/-
Finite direct sums of simple objects: closure properties and the Jordan–Hölder induction.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Simple
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Finite direct sums of simple objects

The statements of this file are about an object `X` of a category that is isomorphic to the
point of a bilimit bicone over a finite family of simple objects, written out as
`∃ n (S : Fin n → C) (b : Bicone S), (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧
Nonempty (X ≅ b.pt)`. They use Mathlib only.

* such objects are closed under isomorphism and binary biproducts, and contain the zero
  objects and the simple objects;
* `TensorCat.exists_mono_isColimit_cokernelCofork_of_bicone`: in a direct sum of `n + 1`
  objects the sum of the first `n` is a subobject, with the last summand as cokernel;
* `TensorCat.induction_simple_extension_of_exists_bicone`: a property of objects that holds
  for zero objects and passes from a subobject to the whole object when the quotient is
  simple holds for every such object;
* `TensorCat.exists_iso_of_simple_of_bicone`: a simple object that is a finite direct sum is
  isomorphic to one of the summands;
* `TensorCat.simple_of_exists_bicone_simple_of_bijective`: in a linear category over a field
  `k`, such an object is simple as soon as its endomorphisms are the scalars.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u

section ZeroMorphisms

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- A zero object is the direct sum of the empty family, whatever property `P` is asked of
the summands. -/
theorem exists_bicone_of_isZero (P : C → Prop) {X : C} (h : IsZero X) :
    ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, P (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  refine ⟨0, Fin.elim0, ⟨X, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
    fun i => i.elim0, ⟨?_, ?_⟩, ⟨Iso.refl _⟩⟩
  · exact { lift := fun s => h.from_ s.pt
            fac := fun s j => j.as.elim0
            uniq := fun s m _ => h.eq_of_tgt _ _ }
  · exact { desc := fun s => h.to_ s.pt
            fac := fun s j => j.as.elim0
            uniq := fun s m _ => h.eq_of_src _ _ }

/-- A zero object is the direct sum of the empty family of simple objects. -/
theorem exists_bicone_simple_of_isZero {X : C} (h : IsZero X) :
    ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) :=
  exists_bicone_of_isZero (fun Y => Simple Y) h

/-- The bicone with one summand `X`, point `X` and identities as inclusion and projection. -/
def oneSummandBicone (X : C) : Bicone (fun _ : Fin 1 => X) where
  pt := X
  π _ := 𝟙 X
  ι _ := 𝟙 X
  ι_π i j := by
    have : i = j := Subsingleton.elim i j
    subst this
    simp

/-- The bicone with one summand is a biproduct bicone. -/
def oneSummandBiconeIsBilimit (X : C) : (oneSummandBicone X).IsBilimit where
  isLimit :=
    { lift := fun s => s.π.app ⟨0⟩
      fac := fun s j => by
        obtain ⟨j⟩ := j
        have : j = 0 := Subsingleton.elim j 0
        subst this
        simp [oneSummandBicone]
      uniq := fun s m h => by
        have := h ⟨0⟩
        simp only [oneSummandBicone, Bicone.toCone_π_app] at this
        exact (Category.comp_id m).symm.trans this }
  isColimit :=
    { desc := fun s => s.ι.app ⟨0⟩
      fac := fun s j => by
        obtain ⟨j⟩ := j
        have : j = 0 := Subsingleton.elim j 0
        subst this
        simp [oneSummandBicone]
      uniq := fun s m h => by
        have := h ⟨0⟩
        simp only [oneSummandBicone, Bicone.toCocone_ι_app] at this
        exact (Category.id_comp m).symm.trans this }

/-- A simple object is the point of a biproduct bicone of one simple object. -/
theorem exists_bicone_simple_of_simple (X : C) [Simple X] :
    ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) :=
  ⟨1, fun _ => X, oneSummandBicone X, fun _ => inferInstance, ⟨oneSummandBiconeIsBilimit X⟩,
    ⟨Iso.refl _⟩⟩

/-- Being a finite direct sum of simple objects is invariant under isomorphism. -/
theorem exists_bicone_simple_of_iso {X Y : C} (e : X ≅ Y)
    (h : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) :
    ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (Y ≅ b.pt) := by
  obtain ⟨n, S, b, hS, hb, ⟨f⟩⟩ := h
  exact ⟨n, S, b, hS, hb, ⟨e.symm ≪≫ f⟩⟩

end ZeroMorphisms

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Transport of a bicone along an isomorphism of its point: the new bicone has the given
object as its point, and is a bilimit if the old one is. -/
theorem exists_bicone_eq_of_iso {X : C} {n : ℕ} {S : Fin n → C} (b : Bicone S)
    (hb : b.IsBilimit) (e : X ≅ b.pt) :
    ∃ b' : Bicone S, Nonempty b'.IsBilimit ∧ b'.pt = X := by
  classical
  let b' : Bicone S :=
    { pt := X
      π := fun i => e.hom ≫ b.π i
      ι := fun i => b.ι i ≫ e.inv
      ι_π := fun i j => by
        by_cases h : i = j
        · subst h; rw [dif_pos rfl]; simp
        · rw [dif_neg h]; simp [bicone_ι_π_ne b h] }
  refine ⟨b', ⟨isBilimitOfTotal b' ?_⟩, rfl⟩
  have := IsBilimit.total hb
  calc ∑ i : Fin n, (e.hom ≫ b.π i) ≫ (b.ι i ≫ e.inv)
      = e.hom ≫ (∑ i : Fin n, b.π i ≫ b.ι i) ≫ e.inv := by
        simp [Preadditive.sum_comp, Preadditive.comp_sum]
    _ = 𝟙 X := by rw [this]; simp

/-- If `X` is a biproduct of `Y` and `Z` (in the form of a binary bicone that is a bilimit)
and `Y`, `Z` are finite direct sums of objects with a property `P`, then so is `X`. -/
theorem exists_bicone_of_binaryBicone (P : C → Prop) {Y Z : C} (c : BinaryBicone Y Z)
    (hc : c.IsBilimit)
    (hY : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, P (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (Y ≅ b.pt))
    (hZ : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, P (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (Z ≅ b.pt)) :
    ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, P (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (c.pt ≅ b.pt) := by
  classical
  obtain ⟨m, S, b, hS, ⟨hb⟩, ⟨f⟩⟩ := hY
  obtain ⟨n, T, b', hT, ⟨hb'⟩, ⟨g⟩⟩ := hZ
  -- the family of all summands, indexed by `Fin m ⊕ Fin n`
  let U : Fin m ⊕ Fin n → C := Sum.elim S T
  let d : Bicone U :=
    { pt := c.pt
      π := fun j => match j with
        | Sum.inl i => c.fst ≫ f.hom ≫ b.π i
        | Sum.inr i => c.snd ≫ g.hom ≫ b'.π i
      ι := fun j => match j with
        | Sum.inl i => b.ι i ≫ f.inv ≫ c.inl
        | Sum.inr i => b'.ι i ≫ g.inv ≫ c.inr
      ι_π := fun j j' => by
        rcases j with i | i <;> rcases j' with i' | i'
        · by_cases h : i = i'
          · subst h; rw [dif_pos rfl]
            change (b.ι i ≫ f.inv ≫ c.inl) ≫ c.fst ≫ f.hom ≫ b.π i = 𝟙 (S i)
            simp
          · rw [dif_neg (fun h' => h (Sum.inl.inj h'))]
            change (b.ι i ≫ f.inv ≫ c.inl) ≫ c.fst ≫ f.hom ≫ b.π i' = 0
            simp [bicone_ι_π_ne _ h]
        · rw [dif_neg (by simp)]
          change (b.ι i ≫ f.inv ≫ c.inl) ≫ c.snd ≫ g.hom ≫ b'.π i' = 0
          simp
        · rw [dif_neg (by simp)]
          change (b'.ι i ≫ g.inv ≫ c.inr) ≫ c.fst ≫ f.hom ≫ b.π i' = 0
          simp
        · by_cases h : i = i'
          · subst h; rw [dif_pos rfl]
            change (b'.ι i ≫ g.inv ≫ c.inr) ≫ c.snd ≫ g.hom ≫ b'.π i = 𝟙 (T i)
            simp
          · rw [dif_neg (fun h' => h (Sum.inr.inj h'))]
            change (b'.ι i ≫ g.inv ≫ c.inr) ≫ c.snd ≫ g.hom ≫ b'.π i' = 0
            simp [bicone_ι_π_ne _ h] }
  have hd : d.IsBilimit := isBilimitOfTotal d (by
    rw [Fintype.sum_sum_type]
    have h1 : ∑ i : Fin m, (c.fst ≫ f.hom ≫ b.π i) ≫ (b.ι i ≫ f.inv ≫ c.inl) =
        c.fst ≫ c.inl := by
      have := IsBilimit.total hb
      calc ∑ i : Fin m, (c.fst ≫ f.hom ≫ b.π i) ≫ (b.ι i ≫ f.inv ≫ c.inl)
          = c.fst ≫ f.hom ≫ (∑ i : Fin m, b.π i ≫ b.ι i) ≫ f.inv ≫ c.inl := by
            simp [Preadditive.sum_comp, Preadditive.comp_sum]
        _ = c.fst ≫ c.inl := by rw [this]; simp
    have h2 : ∑ i : Fin n, (c.snd ≫ g.hom ≫ b'.π i) ≫ (b'.ι i ≫ g.inv ≫ c.inr) =
        c.snd ≫ c.inr := by
      have := IsBilimit.total hb'
      calc ∑ i : Fin n, (c.snd ≫ g.hom ≫ b'.π i) ≫ (b'.ι i ≫ g.inv ≫ c.inr)
          = c.snd ≫ g.hom ≫ (∑ i : Fin n, b'.π i ≫ b'.ι i) ≫ g.inv ≫ c.inr := by
            simp [Preadditive.sum_comp, Preadditive.comp_sum]
        _ = c.snd ≫ c.inr := by rw [this]; simp
    change ∑ i : Fin m, (c.fst ≫ f.hom ≫ b.π i) ≫ (b.ι i ≫ f.inv ≫ c.inl) +
      ∑ i : Fin n, (c.snd ≫ g.hom ≫ b'.π i) ≫ (b'.ι i ≫ g.inv ≫ c.inr) = 𝟙 c.pt
    rw [h1, h2]
    exact IsBilimit.binary_total hc)
  -- reindex by `Fin (m + n)`
  let e : Fin (m + n) ≃ Fin m ⊕ Fin n := finSumFinEquiv.symm
  refine ⟨m + n, U ∘ e, d.whisker e, ?_, ⟨(d.whiskerIsBilimitIff e).symm hd⟩,
    ⟨Iso.refl _⟩⟩
  intro i
  rcases h : e i with j | j
  · simpa [U, h] using hS j
  · simpa [U, h] using hT j

/-- If `X` is a biproduct of `Y` and `Z` (in the form of a binary bicone that is a bilimit)
and `Y`, `Z` are finite direct sums of simple objects, then so is `X`. -/
theorem exists_bicone_simple_of_binaryBicone {Y Z : C} (c : BinaryBicone Y Z)
    (hc : c.IsBilimit)
    (hY : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (Y ≅ b.pt))
    (hZ : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (Z ≅ b.pt)) :
    ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (c.pt ≅ b.pt) :=
  exists_bicone_of_binaryBicone (fun X => Simple X) c hc hY hZ

/-- One step of the series of partial sums of a direct sum: in a bilimit bicone over
`Fin (n + 1)`, a biproduct of the first `n` summands is a subobject, and the projection onto
the last summand is a cokernel of its inclusion. -/
theorem exists_mono_isColimit_cokernelCofork_of_bicone {n : ℕ} {S : Fin (n + 1) → C}
    (b : Bicone S) (hb : b.IsBilimit) [HasBiproduct (fun j : Fin n => S j.castSucc)] :
    ∃ (i : (⨁ fun j : Fin n => S j.castSucc) ⟶ b.pt) (w : i ≫ b.π (Fin.last n) = 0),
      Mono i ∧ Nonempty (IsColimit (CokernelCofork.ofπ (b.π (Fin.last n)) w)) := by
  classical
  let i : (⨁ fun j : Fin n => S j.castSucc) ⟶ b.pt := biproduct.desc fun j => b.ι j.castSucc
  let r : b.pt ⟶ (⨁ fun j : Fin n => S j.castSucc) := biproduct.lift fun j => b.π j.castSucc
  have hir : i ≫ r = 𝟙 _ := by
    apply biproduct.hom_ext'
    intro j
    apply biproduct.hom_ext
    intro j'
    by_cases h : j = j'
    · subst h; simp [i, r]
    · have h' : j.castSucc ≠ j'.castSucc := fun hh => h (Fin.castSucc_injective _ hh)
      simp [i, r, bicone_ι_π_ne b h', biproduct.ι_π_ne _ h]
  have hmono : Mono i := (SplitMono.mk r hir).mono
  have hw : i ≫ b.π (Fin.last n) = 0 := by
    apply biproduct.hom_ext'
    intro j
    have h' : j.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last j).ne
    simp [i, bicone_ι_π_ne b h']
  have hepi : Epi (b.π (Fin.last n)) :=
    (SplitEpi.mk (b.ι (Fin.last n)) (bicone_ι_π_self b _)).epi
  have htot := IsBilimit.total hb
  rw [Fin.sum_univ_castSucc] at htot
  have hzero : ∀ {W : C} (g : b.pt ⟶ W), i ≫ g = 0 →
      ∀ j : Fin n, b.ι j.castSucc ≫ g = 0 := by
    intro W g hg j
    have h1 := biproduct.ι_desc (fun j => b.ι j.castSucc) j
    have h2 : biproduct.ι (fun j : Fin n => S j.castSucc) j ≫ i ≫ g = 0 := by rw [hg]; simp
    rw [← Category.assoc] at h2
    rw [show biproduct.ι (fun j : Fin n => S j.castSucc) j ≫ i = b.ι j.castSucc from h1]
      at h2
    exact h2
  have hfac : ∀ {W : C} (g : b.pt ⟶ W), i ≫ g = 0 →
      b.π (Fin.last n) ≫ b.ι (Fin.last n) ≫ g = g := by
    intro W g hg
    calc b.π (Fin.last n) ≫ b.ι (Fin.last n) ≫ g
        = (∑ j : Fin n, b.π j.castSucc ≫ b.ι j.castSucc +
            b.π (Fin.last n) ≫ b.ι (Fin.last n)) ≫ g := by
          simp [Preadditive.add_comp, Preadditive.sum_comp, hzero g hg]
      _ = g := by rw [htot]; simp
  refine ⟨i, hw, hmono,
    ⟨CokernelCofork.IsColimit.ofπ _ _ (fun {W} g _ => b.ι (Fin.last n) ≫ g) ?_ ?_⟩⟩
  · intro W g hg
    exact hfac g hg
  · intro W g hg m hm
    rw [← cancel_epi (b.π (Fin.last n)), hm, hfac g hg]

/-- One step of the Jordan–Hölder series of a direct sum of simple objects: in a bilimit
bicone over `Fin (n + 1)`, a biproduct of the first `n` summands is a subobject whose
cokernel is the last summand. So a property of objects that passes from a subobject to the
whole object when the quotient is simple passes from that biproduct to the point of the
bicone. -/
theorem induction_simple_extension_bicone_step {P : C → Prop}
    (step : ∀ {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z) (w : i ≫ p = 0), Mono i →
      Nonempty (IsColimit (CokernelCofork.ofπ p w)) → P X → Simple Z → P Y)
    {n : ℕ} {S : Fin (n + 1) → C} (b : Bicone S) (hb : b.IsBilimit)
    [HasBiproduct (fun j : Fin n => S j.castSucc)]
    (hY : P (⨁ fun j : Fin n => S j.castSucc)) (hS : Simple (S (Fin.last n))) :
    P b.pt := by
  obtain ⟨i, w, hi, hp⟩ := exists_mono_isColimit_cokernelCofork_of_bicone b hb
  exact step i (b.π (Fin.last n)) w hi hp hY hS

/-- The Jordan–Hölder induction for the point of a bilimit bicone over a finite family of
simple objects, in a preadditive category with finite biproducts: a property of objects
that holds for zero objects and passes from a subobject to the whole object when the
quotient is simple holds for the point. -/
theorem induction_simple_extension_of_bicone [HasFiniteBiproducts C] {P : C → Prop}
    (zero : ∀ X : C, IsZero X → P X)
    (step : ∀ {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z) (w : i ≫ p = 0), Mono i →
      Nonempty (IsColimit (CokernelCofork.ofπ p w)) → P X → Simple Z → P Y)
    {n : ℕ} {S : Fin n → C} (b : Bicone S) (hb : b.IsBilimit) (hS : ∀ i, Simple (S i)) :
    P b.pt := by
  induction n with
  | zero =>
    refine zero _ ?_
    rw [IsZero.iff_id_eq_zero]
    have := IsBilimit.total hb
    simpa using this.symm
  | succ n ih =>
    exact induction_simple_extension_bicone_step step b hb
      (ih (biproduct.bicone _) (biproduct.isBilimit _) (fun j => hS _)) (hS _)

/-- The Jordan–Hölder induction for finite direct sums of simple objects: in a preadditive
category with finite biproducts, a property of objects that holds for zero objects and
passes from a subobject to the whole object when the quotient is simple holds for every
object that is a finite direct sum of simple objects. -/
theorem induction_simple_extension_of_exists_bicone [HasFiniteBiproducts C] {P : C → Prop}
    (zero : ∀ X : C, IsZero X → P X)
    (step : ∀ {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z) (w : i ≫ p = 0), Mono i →
      Nonempty (IsColimit (CokernelCofork.ofπ p w)) → P X → Simple Z → P Y)
    {X : C} (h : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) : P X := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := h
  obtain ⟨b', ⟨hb'⟩, rfl⟩ := exists_bicone_eq_of_iso b hb e
  exact induction_simple_extension_of_bicone zero step b' hb' hS

/-- A simple object that is a direct sum of a finite family of objects is isomorphic to one
of the summands (and there is at least one summand). -/
theorem exists_iso_of_simple_of_bicone {X : C} [Simple X] {n : ℕ} {S : Fin n → C}
    (b : Bicone S) (hb : b.IsBilimit) (e : X ≅ b.pt) : ∃ i, Nonempty (X ≅ S i) := by
  classical
  -- some summand is not killed, since the identity of `X` is not zero
  have htot := IsBilimit.total hb
  have hex : ∃ i, b.ι i ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have h0 : 𝟙 b.pt = 0 := by rw [← htot]; simp [hcon]
    have h1 : 𝟙 X = 0 := by
      calc 𝟙 X = e.hom ≫ 𝟙 b.pt ≫ e.inv := by simp
        _ = 0 := by rw [h0]; simp
    exact id_nonzero X h1
  obtain ⟨i, hi⟩ := hex
  have hmono : Mono (b.ι i ≫ e.inv) :=
    (SplitMono.mk (e.hom ≫ b.π i) (by simp)).mono
  have hne : b.ι i ≫ e.inv ≠ 0 := by
    intro h
    apply hi
    calc b.ι i = (b.ι i ≫ e.inv) ≫ e.hom := by simp
      _ = 0 := by rw [h]; simp
  have hiso : IsIso (b.ι i ≫ e.inv) := isIso_of_mono_of_nonzero hne
  exact ⟨i, ⟨(asIso (b.ι i ≫ e.inv)).symm⟩⟩

end Preadditive

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- A finite direct sum of simple objects whose endomorphisms are exactly the scalars is
simple: among the simple summands there is one (else the identity is zero) and only one
(else two of the projections onto summands are non-zero scalars with product zero). -/
theorem simple_of_exists_bicone_simple_of_bijective {X : C}
    (h : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt))
    (hb : Function.Bijective (algebraMap k (End X))) : Simple X := by
  classical
  obtain ⟨n, S, b, hS, ⟨hbl⟩, ⟨e⟩⟩ := h
  -- the idempotent of `X` cut out by the `i`-th summand
  let p : Fin n → End X := fun i => e.hom ≫ b.π i ≫ b.ι i ≫ e.inv
  have hp_ne : ∀ i, p i ≠ 0 := by
    intro i h0
    have h1 : b.ι i ≫ e.inv ≫ p i ≫ e.hom ≫ b.π i = 𝟙 (S i) := by
      simp [p]
    rw [h0] at h1
    simp only [zero_comp, comp_zero] at h1
    exact id_nonzero (S i) h1.symm
  have hp_mul : ∀ i j, i ≠ j → p i ≫ p j = 0 := by
    intro i j hij
    simp only [p, Category.assoc, Iso.inv_hom_id_assoc]
    rw [bicone_ι_π_ne_assoc b hij]
    simp
  have hsum : ∑ i, p i = 𝟙 X := by
    have := IsBilimit.total hbl
    calc ∑ i, p i = e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv := by
          simp only [p, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
      _ = 𝟙 X := by rw [this]; simp
  -- at most one summand
  have hsub : ∀ i j : Fin n, i = j := by
    intro i j
    by_contra hij
    obtain ⟨a, ha⟩ := hb.2 (p i)
    obtain ⟨c, hc⟩ := hb.2 (p j)
    have h0 : algebraMap k (End X) (c * a) = algebraMap k (End X) 0 := by
      rw [map_mul, map_zero, ha, hc, End.mul_def]
      exact hp_mul i j hij
    rcases mul_eq_zero.mp (hb.1 h0) with h | h
    · exact hp_ne j (by rw [← hc, h, map_zero])
    · exact hp_ne i (by rw [← ha, h, map_zero])
  -- at least one summand
  have hne : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      exfalso
      have h1 : (𝟙 X : End X) = 0 := by rw [← hsum]; simp
      have h2 : algebraMap k (End X) 1 = algebraMap k (End X) 0 := by
        rw [map_one, map_zero]; exact h1
      exact one_ne_zero (hb.1 h2)
    · exact h0
  let i₀ : Fin n := ⟨0, hne⟩
  have hid : e.hom ≫ b.π i₀ ≫ b.ι i₀ ≫ e.inv = 𝟙 X := by
    rw [← hsum]
    have : (Finset.univ : Finset (Fin n)) = {i₀} := by
      ext i; simpa using hsub i i₀
    rw [this, Finset.sum_singleton]
  have := hS i₀
  refine Simple.of_iso (Y := S i₀) ⟨e.hom ≫ b.π i₀, b.ι i₀ ≫ e.inv, ?_, ?_⟩
  · simpa using hid
  · simp

end Linear

end TensorCat
